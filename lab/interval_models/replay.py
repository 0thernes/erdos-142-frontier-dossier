"""Verify the four interval models together, from their original sibling sources."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
import time


HERE = Path(__file__).resolve().parent
REV = "56a005855ea17e0b0958f73ec801ae140b0a1679"
TOOL = "leanprover/lean4:v4.35.0"
IMPORTS = {
    "Doubling": ("uniform_doubling/Doubling.lean",
                 "92416e535e025e67324c85c3cfecc4c611e80bf3a3913bfb47affc2dba6b4ef6"),
    "FiveThirds": ("five_thirds/Envelope.lean",
                   "ca9a23f51548e92049128f9e38bc2314c21d62c1084ee2442b73987f9b34ef72"),
    "IntervalGrowth": ("interval_growth/IntervalGrowth.lean",
                       "565c92f604dab390e49de0a3ab1734c9be31c91628911436ba563869c8007220"),
    "Interval": ("power_residual/Interval.lean",
                 "1f521d63f95b61cfcb9ac29403f62e88fc91bf184466cb9ca933c5507663bc71"),
}
THEOREMS = ["boolean_rk", "predicate_rk", "agree", "agreement_iff", "bounds"]


def replay(lab, lib, lean):
    rev = subprocess.check_output(["git", "-C", lib, "rev-parse", "HEAD"], text=True).strip()
    if rev != REV:
        raise SystemExit(f"Expected Mathlib {REV}, found {rev}")
    subprocess.run(["git", "-C", lib, "diff", "--quiet", "HEAD", "--"], check=True)
    tool = [str(lean.resolve())] if lean else ["lean", "+" + TOOL]
    version = subprocess.check_output(tool + ["--version"], text=True).strip()
    if not re.search(r"version 4\.35\.0[,\s)]", version):
        raise SystemExit(f"Unexpected compiler {version}")
    print(version)
    print("Mathlib", rev)
    packages = [lib, *sorted((lib / ".lake/packages").iterdir())]
    libraries = [str(p / ".lake/build/lib/lean") for p in packages if p.is_dir()]
    sources = {}
    for name, (relative, expected) in IMPORTS.items():
        data = (lab / relative).read_bytes()
        if sha256(data).hexdigest() != expected:
            raise SystemExit(f"Unexpected source bytes in {relative}. Check LF line endings.")
        sources[name] = data
    sources["IntervalModels"] = (HERE / "IntervalModels.lean").read_bytes()
    reports = []
    with TemporaryDirectory(dir=HERE) as directory:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([directory, *libraries]),
                   LEAN_NUM_THREADS="1")
        for name, source in sources.items():
            if re.search(rb"\b(sorry|admit|axiom|native_decide|unsafe)\b", source):
                raise SystemExit(f"Review the source for {name}")
            src = Path(directory) / (name + ".lean")
            src.write_bytes(source)
            for attempt in range(4):
                proc = subprocess.run(tool + ["-j1", "-DwarningAsError=true", "-o",
                                              name + ".olean", src.name], cwd=directory,
                                      env=env, capture_output=True, encoding="utf-8")
                if (not proc.returncode or "failed to read file" not in proc.stdout + proc.stderr
                        or attempt == 3):
                    break
                time.sleep(2 ** attempt)
            if proc.returncode or proc.stderr:
                raise SystemExit(proc.stdout + proc.stderr)
            lines = proc.stdout.splitlines()
            if name == "IntervalModels":
                expected = [f"'IntervalModels.{t}' depends on axioms: "
                            "[propext, Classical.choice, Quot.sound]" for t in THEOREMS]
                if lines != expected:
                    raise SystemExit(proc.stdout + "\nBridge reports differ from expected declarations")
            print(name, "compiled with", len(lines), "dependency reports", flush=True)
            reports.extend(lines)
    if reports != (HERE / "axioms.txt").read_text(encoding="utf-8").splitlines():
        raise SystemExit("Dependency reports differ from axioms.txt")
    print("\n".join(reports))
    print("All five modules and dependency reports verified.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lab", type=Path, default=HERE.parent, help="directory of the sibling studies")
    parser.add_argument("--mathlib", type=Path, required=True, help="clean built Mathlib checkout")
    parser.add_argument("--lean", type=Path, help="direct Lean executable instead of elan")
    args = parser.parse_args()
    replay(args.lab.resolve(), args.mathlib.resolve(), args.lean)
