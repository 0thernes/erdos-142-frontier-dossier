"""Check the proof and exact regression output in a pinned Mathlib checkout."""
from pathlib import Path
import argparse
import os
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REV = "56a005855ea17e0b0958f73ec801ae140b0a1679"
TRUST = {"propext", "Classical.choice", "Quot.sound"}


def run(cmd, cwd, env):
    p = subprocess.run(cmd, cwd=cwd, env=env, text=True, encoding="utf-8",
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        raise RuntimeError(f"{cmd[0]} exited {p.returncode}\n{p.stdout}")
    return p.stdout.strip()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("mathlib", type=Path, help="built Mathlib checkout")
    ap.add_argument("--lean", default="lean")
    args = ap.parse_args()
    src = (HERE / "Ranks.lean").read_text(encoding="utf-8")
    if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", src):
        raise ValueError("unexpected declaration or tactic")
    lib = args.mathlib.resolve(strict=True)
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    if run(["git", "rev-parse", "HEAD"], lib, env) != REV:
        raise ValueError(f"expected Mathlib {REV}")
    if (lib / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.35.0":
        raise ValueError("wrong toolchain pin")
    deps = [lib, *sorted((lib / ".lake/packages").iterdir())]
    env["LEAN_PATH"] = os.pathsep.join(str(x / ".lake/build/lib/lean") for x in deps)
    version = run([args.lean, "--version"], lib, env)
    if "version 4.35.0," not in version:
        raise ValueError(version)
    out = run([args.lean, "-j1", "-DwarningAsError=true", str(HERE / "Ranks.lean")], lib, env)
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out)
    expected = ["RankConcentration.jump", "RankConcentration.prefixBound"]
    if [name for name, _ in reports] != expected or src.count("#print axioms") != 2:
        raise ValueError(out)
    for name, items in reports:
        if not set(items.split(", ")) <= TRUST:
            raise ValueError(name)
    tests = run([sys.executable, "-I", "-B", "stress.py"], HERE, env)
    record = f"{out}\n{tests}\n"
    if record != (HERE / "verification.txt").read_text(encoding="utf-8"):
        raise ValueError("unexpected proof or stress output\n" + record)
    print(version)
    print(record, end="")


if __name__ == "__main__":
    main()
