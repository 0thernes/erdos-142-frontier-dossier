"""Check the cited formal-conjectures PR revision without using any patched evaluator.

Requires Python 3.11+, Git, Lean/Lake 4.34.1, and the indicated checkout
with its pinned Mathlib oleans available. All temporary files stay beside this file.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
HEAD = "fca52ff4361f70ae3352bdc49481bbb7c0127be4"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
AST = "FormalConjecturesForMathlib/Analysis/SpecialFunctions/ExpLogExpr.lean"
BLOB = "cbdc984be90e5097fd3d7300f6452aea60c0c751"
NAMES = ["selector_nat", "periodic_rat", "table_eval", "idempotent", "nonunit", "drop_one_log"]
EXPECTED = "[propext, Classical.choice, Quot.sound]"


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def command(args, root, env):
    proc = subprocess.run(args, cwd=root, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode:
        sys.stdout.buffer.write(proc.stdout)
        sys.stdout.buffer.flush()
        raise SystemExit(proc.returncode)
    return proc.stdout


def run(root, inside):
    env = {k: v for k, v in os.environ.items() if k not in
           ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE")}
    env.update(GIT_OPTIONAL_LOCKS="0", PYTHONDONTWRITEBYTECODE="1",
               TMP=str(HERE), TEMP=str(HERE), LEAN_NUM_THREADS="2")
    git = lambda *a: command(["git", *a], root, env)
    rev = lambda *a: git(*a).decode().strip()
    require(rev("rev-parse", "HEAD") == HEAD, "unexpected project commit")
    require(rev("-C", ".lake/packages/mathlib", "rev-parse", "HEAD") == MATHLIB, "unexpected mathlib")
    require(rev("rev-parse", HEAD + ":" + AST) == BLOB, "unexpected syntax source")
    if not inside:
        # Re-enter with the checkout's local dependency path. No global writes.
        subprocess.run(["lake", "env", sys.executable, "-I", "-B", str(Path(__file__).resolve()),
                        str(root), "--inside"], cwd=root, env=env, check=True)
        return
    prefix = Path(command(["lean", "--print-prefix"], root, env).decode().strip())
    lean = str(prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean"))
    ver = command([lean, "--version"], root, env).decode().strip()
    require("version 4.34.1," in ver, "unexpected Lean release")
    print(ver, flush=True)
    paths = [str((root / p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep) if p]
    old = (root / ".lake/build/lib/lean").resolve()
    # Exclude any old olean tree that could contain the local syntax object.
    deps = [p for p in paths if Path(p) != old and not (Path(p) / Path(AST).with_suffix(".olean")).exists()]
    print("Project", HEAD, "Mathlib", MATHLIB, flush=True)
    raw = git("cat-file", "blob", HEAD + ":" + AST)
    digest = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    require(digest == BLOB, "blob digest failed")
    print("Original evaluator blob", digest, flush=True)
    with tempfile.TemporaryDirectory(prefix="proof-", dir=HERE) as tmp:
        work = Path(tmp).resolve()
        target = work / AST
        target.parent.mkdir(parents=True)
        target.write_bytes(raw)
        obj = target.with_suffix(".olean")
        env["LEAN_PATH"] = os.pathsep.join([str(work), *deps])
        args = [lean, "-j2", "-DwarningAsError=true"]
        command([*args, "-o", str(obj), str(target)], work, env)
        proof = work / "PeriodicSelector.lean"
        proof.write_bytes((HERE / proof.name).read_bytes())
        deps_out = command([*args, "--deps", str(proof)], work, env).decode().splitlines()
        require(any((work / v.strip()).resolve() == obj for v in deps_out), "wrong evaluator imported")
        print("Fresh original evaluator imported", flush=True)
        report = command([*args, str(proof)], work, env).decode()
        print(report, end="")
        actual = re.findall(r"'Review142\.(\w+)' depends on axioms: (\[[^\]]+\])", report)
        require(actual == [(n, EXPECTED) for n in NAMES], "unrecognized axiom report")
        print("Companion SHA256", hashlib.sha256(proof.read_bytes()).hexdigest())
        print("PASS")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("--inside", action="store_true", help=argparse.SUPPRESS)
    opt = parser.parse_args()
    run(opt.checkout.resolve(strict=True), opt.inside)
