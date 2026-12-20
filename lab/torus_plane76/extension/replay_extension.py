# SPDX-License-Identifier: Apache-2.0
"""Recheck the incidence data, rebuild the pin and check the extension."""
from pathlib import Path
import argparse
import hashlib
import os
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
PIN = "42040e9e849f98cf3a2a6366341924f91ea3cb2c"
LEAN = ["lean", "+leanprover/lean4:v4.35.0", "-j2"]
UPSTREAM = ["GridCore", "F3Geometry", "C9Cube3D", "NoLine27"]
LOCAL = [
    (BASE / "Plane76.lean", 6),
    (BASE / "catalogue" / "Catalogue.lean", 3),
    (BASE / "catalogue" / "CatalogueSound.lean", 2),
    (BASE / "catalogue" / "Codec.lean", 3),
    (HERE / "Normalize.lean", 5),
    (HERE / "NormalizedCatalogue.lean", 3),
    (HERE / "JoinData.lean", 0),
    (HERE / "JoinCheck.lean", 2),
    (HERE / "Coverage.lean", 5),
    (BASE / "catalogue" / "FormData.lean", 0),
    (BASE / "catalogue" / "FormChecks.lean", 3),
    (BASE / "catalogue" / "FormBridge.lean", 3),
    (BASE / "cross" / "Blocks.lean", 0),
    (BASE / "cross" / "Cross.lean", 3),
    (BASE / "cross" / "SixLines.lean", 3),
]


def check(cwd, env, mod, data, minimum=0):
    (cwd / (mod + ".lean")).write_bytes(data)
    print("source", mod, hashlib.sha256(data).hexdigest(), flush=True)
    out = subprocess.run(LEAN + ["-o", mod + ".olean", mod + ".lean"], cwd=cwd,
                         env=env, text=True, encoding="utf-8",
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(out.stdout, end="", flush=True)
    out.check_returncode()
    rows = [r for r in out.stdout.splitlines() if "depends on axioms:" in r]
    if len(rows) < minimum or any("sorryAx" in r or "native_decide" in r for r in rows):
        raise RuntimeError("Missing report or unapproved dependency")
    if minimum and any(not r.endswith("[propext, Classical.choice, Quot.sound]")
                       and not r.endswith("[propext, Quot.sound]")
                       and not r.endswith("[propext]") for r in rows):
        raise RuntimeError("Unexpected axioms in " + mod)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, required=True)
    p.add_argument("--cached", action="store_true",
                   help="Use the existing repository .olean cache instead of rebuilding the pin.")
    args = p.parse_args()
    repo = args.repo.resolve()
    for opts in [[], ["--direct"]]:
        subprocess.run([sys.executable, "-B", str(HERE / "trace_join.py"), *opts], check=True)
    with tempfile.TemporaryDirectory(dir=HERE) as name:
        tmp = Path(name)
        lp = str(tmp)
        if args.cached:
            print("Using local dependency cache. This mode does not authenticate the cached objects.")
            lp += os.pathsep + str(repo / ".lake" / "build" / "lib" / "lean")
        env = dict(os.environ, LEAN_PATH=lp)
        if not args.cached:
            (tmp / "TorusReducible").mkdir()
            for mod in UPSTREAM:
                module = "TorusReducible/" + mod
                data = subprocess.check_output(["git", "-C", str(repo), "show",
                                                f"{PIN}:{module}.lean"])
                check(tmp, env, module, data)
        for path, minimum in LOCAL:
            check(tmp, env, path.stem, path.read_bytes(), minimum)
    print("PASS. The two routes still assume table coverage or SixCoverage as explicit hypotheses.")


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(errors="replace")
    main()
