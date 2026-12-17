# SPDX-License-Identifier: Apache-2.0
"""Rebuild the conditional Lean proof and both C++ catalogue passes."""
from __future__ import annotations

import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

BASE = Path(__file__).resolve().parent
REVISION = "42040e9e849f98cf3a2a6366341924f91ea3cb2c"
MODULES = ["GridCore", "F3Geometry", "C9Cube3D", "NoLine27"]
LEAN = ["lean", "+leanprover/lean4:v4.35.0", "-j2"]
HIST = "3528,2034,2034,954,2034,882,954,486,2034,954,882,486,954,486,486,0"


def run(args: list[str], cwd: Path, env=None) -> str:
    print("+", " ".join(args), flush=True)
    result = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, encoding="utf-8")
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    return result.stdout


def replay(work: Path, repo: Path | None, compile_paper: bool) -> None:
    binary = work / ("plane.exe" if os.name == "nt" else "plane")
    run(["g++", "-std=c++20", "-O3", "-Wall", "-Wextra", "-Werror",
         str(BASE / "plane.cpp"), "-o", str(binary)], work)
    for mode, expected in [([], 24), (["--direct"], 6084)]:
        report = run([str(binary), *mode], work)
        for line in [f"pair_reps={expected} covered=6084 forms=78",
                     "extendible_pairs=2268 lines=32616 centre_classes=1962",
                     "shared=1647 joint=420138", "five_fibre_pass=19188",
                     "side_mask_histogram=" + HIST, "all_four_sides=0", "PASS"]:
            if line not in report.splitlines():
                raise RuntimeError("Missing result " + line)
    if repo is not None:
        # Read git objects directly so concurrent checkout changes cannot affect the proof.
        env = dict(os.environ, LEAN_PATH=str(work))
        (work / "TorusReducible").mkdir()
        for name in MODULES:
            module = f"TorusReducible/{name}"
            data = subprocess.check_output(["git", "-C", str(repo), "show",
                                            f"{REVISION}:{module}.lean"])
            print(module, hashlib.sha256(data).hexdigest())
            (work / (module + ".lean")).write_bytes(data)
            run(LEAN + ["-o", module + ".olean", module + ".lean"], work, env)
        (work / "Plane76.lean").write_bytes((BASE / "Plane76.lean").read_bytes())
        report = run(LEAN + ["Plane76.lean"], work, env)
        found = [line for line in report.splitlines() if "depends on axioms:" in line]
        if len(found) < 6 or any(not x.endswith("[propext, Classical.choice, Quot.sound]")
                                for x in found):
            raise RuntimeError("Unexpected Lean axiom report")
    if compile_paper:
        (work / "Plane76.tex").write_bytes((BASE / "Plane76.tex").read_bytes())
        run(["tectonic", "-X", "compile", "Plane76.tex"], work)
        if not (work / "Plane76.pdf").read_bytes().startswith(b"%PDF-"):
            raise RuntimeError("Invalid PDF")
    print("PASS. The exhaustive local test is external to Lean.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--repo", type=Path, help="checkout containing the pinned torus commit")
    mode.add_argument("--cpp-only", action="store_true", help="skip the Lean rebuild")
    parser.add_argument("--paper", action="store_true", help="also compile the paper with Tectonic")
    args = parser.parse_args()
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(errors="replace")
    with tempfile.TemporaryDirectory(prefix="replay-", dir=BASE) as tmp:
        replay(Path(tmp), args.repo.resolve() if args.repo else None, args.paper)


if __name__ == "__main__":
    main()
