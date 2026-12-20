"""Replay the public declarations against the pinned Lean release."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
ORDER = "Transfer Differences Graph Chang RankBudget Fibres GraphRank TraceSeven TraceForm Rounds Witnesses Barrier Bogolyubov SpectralRank DensitySteps OracleCases".split()
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def run(cmd, work, env):
    p = subprocess.run(cmd, cwd=work, env=env, capture_output=True,
                       encoding="utf-8", errors="replace", timeout=600)
    check(p.returncode == 0, f"{cmd} failed\n{p.stdout}\n{p.stderr}")
    return p.stdout + p.stderr


def manifest():
    listed = {}
    for row in (ROOT / "SHA256SUMS").read_text().splitlines():
        digest, name = row.split("  ", 1)
        check(name == Path(name).name and name not in listed, name)
        listed[name] = digest
    files = {p.name for p in ROOT.iterdir() if p.is_file() and
             p.name != "SHA256SUMS" and p.suffix not in
             {".aux", ".log", ".out", ".olean", ".ilean", ".toc"}}
    check(files == set(listed), f"Study inventory mismatch {files ^ set(listed)}")
    for name, digest in listed.items():
        check(hashlib.sha256((ROOT/name).read_bytes()).hexdigest() == digest, name)


def audit(text):
    reports = {}
    for match in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text):
        name, raw = match.groups()
        axioms = sorted(x.strip() for x in (raw or "").split(",") if x.strip())
        check(name not in reports and set(axioms) <= ALLOWED, match.group())
        reports[name] = axioms
    return reports


def replay():
    reports = {}
    version = (ROOT/"lean-toolchain").read_text().strip()
    check(version == "leanprover/lean4:v4.36.0", "Unexpected toolchain")
    check({p.stem for p in ROOT.glob("*.lean")} == set(ORDER), "Unlisted Lean sources")
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        work = Path(tmp)
        env = {**os.environ, "LEAN_PATH": str(work), "LEAN_NUM_THREADS": "1"}
        shutil.copy(ROOT/"lean-toolchain", work)
        check("version 4.36.0," in run(["lean", "--version"], work, env), version)
        for module in ORDER:
            name = module + ".lean"
            source = (ROOT/name).read_text("utf-8")
            code = re.sub(r"/-.*?-/|--[^\n]*", "", source, flags=re.S)
            check(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|run_tac|run_cmd|implemented_by)\b", code), name)
            # Rebuild with a dependency query for every named, public theorem.
            namespace = ""
            expected = []
            for line in code.splitlines():
                if line.startswith("namespace "):
                    namespace = line.split()[1]
                if line.startswith("theorem "):
                    expected.append(namespace + "." + line.split()[1])
            check(expected and len(set(expected)) == len(expected), name)
            body = re.sub(r"(?m)^#print axioms .*$", "", source)
            queries = "".join("\n#print axioms " + q for q in expected)
            (work/name).write_text(body + queries + "\n", encoding="utf-8")
            result = run(["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "-o", module+".olean", name], work, env)
            actual = audit(result)
            check(set(expected) == set(actual), f"{name} dependency mismatch\n{result}")
            check(not reports.keys() & actual.keys(), name)
            reports.update(actual)
            print(f"{module} passed, {len(actual)} dependency reports", flush=True)
    return reports


if __name__ == "__main__":
    manifest()
    actual = replay()
    check(actual == json.loads((ROOT/"dependencies.json").read_text()), "Unexpected theorem or dependency change")
    subprocess.run([sys.executable, "-B", str(ROOT/"check_examples.py")], check=True)
    print(f"Passed {len(actual)} declaration checks across {len(ORDER)} Lean files")

