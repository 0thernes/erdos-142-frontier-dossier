"""Verify the packaged bytes, elaborate from source, replay independent finite tests."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

BASE = Path(__file__).resolve().parent
LEAN = os.environ.get("LEAN_EXE", "lean")
PIN = "d5a0a089a8e9074e62fd4e038f416f8056aef99b9d12b94dab41a9e03d17d9f5"
NAMES = set("disjoint midpoint united addCounts movedCount shortUnion subadd deletion".split())

def require(condition, message):
    if not condition:
        raise SystemExit(message)

def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()

def run(cmd, work):
    env = dict(os.environ, LEAN_PATH=str(work), LEAN_NUM_THREADS="2")
    p = subprocess.run(cmd, cwd=work, env=env, encoding="utf8",
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(p.stdout, end="", flush=True)
    require(p.returncode == 0, "Command failed: " + " ".join(map(str, cmd)))
    return p.stdout

def main():
    seen = set()
    for line in (BASE / "SHA256SUMS").read_text(encoding="utf8").splitlines():
        val, name = line.split("  ", 1)
        require(Path(name).name == name and name not in seen, "Bad manifest entry")
        require(digest(BASE / name) == val, "Hash mismatch for " + name)
        seen.add(name)
    expected = {"ShiftPair.lean","Triangle.lean","lean-toolchain","check.py",
                "checks.json","paper.tex","paper.pdf","README.md","LICENSE",
                "THIRD_PARTY_NOTICES.md","verify.py","Statements.lean"}
    require(seen == expected and digest(BASE / "Triangle.lean") == PIN, "Incomplete or changed sources")
    print("PASS",len(seen),"payload hashes and Triangle source pin",flush=True)
    with tempfile.TemporaryDirectory(prefix="block-replay-") as temp:
        work = Path(temp)
        for f in seen:
            if f.endswith(".lean") or f in {"lean-toolchain","check.py","checks.json"}:
                shutil.copyfile(BASE / f, work / f)
        info = run([LEAN, "--version"], work)
        require(re.search(r"version 4\.35\.0(?:[ ,)]|$)", info), "Expected Lean 4.35.0")
        reports = {}
        for module in ["Triangle", "ShiftPair"]:
            out = run([LEAN,"-j2","-DwarningAsError=true","-o",module+".olean",module+".lean"],work)
            for name, deps in re.findall(r"'ShiftPair\.(\w+)' depends on axioms:\s*\[([^\]]+)\]",out):
                require(name not in reports, "Duplicate axiom report")
                reports[name] = set(deps.replace("\n"," ").split(", "))
        run([LEAN, "-j2", "-DwarningAsError=true", "Statements.lean"], work)
        print("PASS both independent statement checks", flush=True)
        require(set(reports) == NAMES, "Missing or unexpected axiom report")
        for name in sorted(NAMES):
            expected_axioms = {"propext", "Quot.sound"}
            if name not in {"disjoint", "addCounts", "movedCount"}:
                expected_axioms.add("Classical.choice")
            require(reports[name] == expected_axioms, "Check dependencies of " + name)
        print("PASS eight dependency reports",flush=True)
        run([sys.executable,"-B","check.py"],work)
        print("PASS clean elaboration and finite replay. The doubling question remains open.")

if __name__ == "__main__":
    main()
