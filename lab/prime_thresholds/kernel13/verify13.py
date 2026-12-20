# SPDX-License-Identifier: Apache-2.0
"""Recheck all 91 patterns, the exact values and the reduction to three primes."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PIN = "bc1decf57c303804575d6f3299f13d32f3135555"
LEAN = "+leanprover/lean4:v4.35.0"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check_eleven(root, eleven):
    """Check declaration identity as well as the upstream checker's counts."""
    record = (eleven / "Replay.txt").read_text(encoding="utf8").splitlines()
    if record[:3] != ["Lean 4.35.0", "Dependency: 0thernes/erdos142-mrst-all-prime " + PIN, ""]:
        raise RuntimeError("Unexpected eleven-term replay header")
    expected = record[3:]
    actual = [
        line for log in root.glob("*.log")
        for line in log.read_text(encoding="utf8").splitlines()
        if " depends on axioms: " in line
    ]
    names = [line.partition("' depends on axioms: ")[0] for line in expected]
    if len(set(names)) != 18 or len(expected) != 18 or sorted(actual) != sorted(expected):
        raise RuntimeError("Eleven-term declaration reports differ from kernel11/Replay.txt")
    print("Matched all 18 eleven-term declarations and their dependencies.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mrst", type=Path, required=True)
    parser.add_argument("--eleven", type=Path, default=HERE.parent / "kernel11")
    parser.add_argument("--scratch", type=Path)
    args = parser.parse_args()
    project = args.mrst.resolve()
    eleven = args.eleven.resolve()
    if subprocess.check_output(["git", "-C", project, "rev-parse", "HEAD"], text=True).strip() != PIN:
        raise RuntimeError("Wrong MRST revision")
    if subprocess.check_output(["git", "-C", project, "status", "--porcelain"]):
        raise RuntimeError("Use a clean MRST checkout")
    env = dict(os.environ, MRST_ROOT=str(project), LEAN_NUM_THREADS="1")
    env.pop("LEAN_PATH", None)
    subprocess.run(["lake", LEAN, "build", "MRST.MainTheorem", "MRST.SmallPrimes"],
                   cwd=project, env=env, check=True)
    with tempfile.TemporaryDirectory(dir=args.scratch) as tmp:
        root = Path(tmp)
        for src in list(eleven.glob("*.lean")) + [eleven / "verify11.py"]:
            shutil.copyfile(src, root / src.name)
        subprocess.run([sys.executable, "-B", "verify11.py", "--memory", "6144"], env=env, cwd=root, check=True)
        check_eleven(root, eleven)
        lib = project / ".lake/build/lib/lean"
        env["LEAN_PATH"] = os.pathsep.join([str(root), str(lib)])
        names = ["WFWords", "WFTab13", "WFMask13", "WFCover13"]
        names += [f"WFRow13_{i}" for i in range(13)]
        names += ["WFFinal13", "WFAggregate", "WFJoint13"]
        results = []
        for name in names:
            src = HERE / (name + ".lean")
            shutil.copyfile(src, root / src.name)
            print("Checking", name, flush=True)
            cmd = ["lean", LEAN, "-j1", "-DwarningAsError=true", "-o", name+".olean", src.name]
            proc = subprocess.run(cmd, env=env, cwd=root, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, encoding="utf8")
            print(proc.stdout, end="", flush=True)
            proc.check_returncode()
            reports = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$", proc.stdout, re.M)
            if len(reports) != src.read_text(encoding="utf8").count("#print axioms"):
                raise RuntimeError("Unexpected report count for " + name)
            for decl, deps in reports:
                if set(deps.split(", ")) - ALLOWED:
                    raise RuntimeError("Unexpected dependency of " + decl)
                results.append((decl, deps))
        actual = "".join(f"'{decl}' depends on axioms: [{deps}]\n" for decl, deps in results)
        if actual != (HERE / "axioms.txt").read_text(encoding="utf8"):
            raise RuntimeError("Declaration reports differ from the recorded results")
        print(f"Verified 91 patterns, four extremal sizes and {len(results)} reports.")


if __name__ == "__main__":
    main()
