"""Replay the core files in a fresh directory, optionally with the pinned H5 bridge."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
REV = "4f3fc672eab94e57084ed8b7331e3945a350e045"
H5 = "Neon4Erdos142/HeisenbergH5"
SHA = "f4d85a097cef0bf4511f9a26d272875ea9b6b600e3e20acc37d3f567aba21216"
LEAN = ["lean", "+leanprover/lean4:v4.35.0"]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def check(work, env, name, code, expected=None):
    path = work / (name + ".lean")
    path.parent.mkdir(exist_ok=True)
    path.write_bytes(code)
    if re.search(rb"\b(sorry|admit|axiom|native_decide)\b", code) and expected is not None:
        raise ValueError(f"unexpected proof shortcut in {name}")
    print(f"{hashlib.sha256(code).hexdigest()}  {name}.lean", flush=True)
    command = LEAN + ["-j1", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"]
    proc = subprocess.run(command, cwd=work, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    print(proc.stdout, end="", flush=True)
    proc.check_returncode()
    rows = re.findall(r"depends on axioms: \[([^\]]*)\]", proc.stdout)
    if expected is not None and len(rows) != expected:
        raise RuntimeError(f"{name} returned {len(rows)} axiom reports, expected {expected}")
    for row in rows:
        if not set(row.split(", ")) <= AXIOMS:
            raise RuntimeError(f"unexpected axiom set in {name}: {row}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dossier", type=Path, help="local clone containing the pinned Dossier commit")
    args = parser.parse_args()
    env = {key: val for key, val in os.environ.items() if not key.startswith("GIT_")}
    with tempfile.TemporaryDirectory(prefix="replay-", dir=HERE) as tmp:
        work = Path(tmp)
        env.update(LEAN_PATH=tmp, TMP=tmp, TEMP=tmp)
        subprocess.run(LEAN + ["--version"], env=env, cwd=work, check=True)
        for name, n in [("Shear", 6), ("Lines", 4)]:
            check(work, env, name, (HERE / (name + ".lean")).read_bytes(), n)
        if args.dossier:
            code = subprocess.check_output(["git", "-C", str(args.dossier.resolve()), "show",
                                            f"{REV}:lean/{H5}.lean"], env=env, cwd=work)
            if hashlib.sha256(code).hexdigest() != SHA:
                raise RuntimeError("Dossier file hash differs from the pinned source")
            check(work, env, H5, code)
            check(work, env, "Bridge", (HERE / "Bridge.lean").read_bytes(), 6)
    print("PASS core" + (" and Dossier bridge" if args.dossier else ""))


if __name__ == "__main__":
    main()
