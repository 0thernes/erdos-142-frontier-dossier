"""Rebuild all finite exhaustions from source in a fresh directory."""
from pathlib import Path
import argparse, json, os, subprocess as sp, sys
src = Path(__file__).resolve().parent

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("out", type=Path, help="new scratch directory")
    p.add_argument("-j", type=int, default=2, help="OpenMP threads")
    p.add_argument("--cxx", default="g++")
    args = p.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    if sys.byteorder != "little" or args.j < 1:
        p.error("requires a little-endian host and at least one thread")
    env = dict(os.environ, OMP_NUM_THREADS=str(args.j))
    for name, log in [("Classes.hpp", "classes"), ("Multiplicity.cpp", "multiplicity"),
                      ("Search.cpp", "verified"), ("Direct.cpp", "direct")]:
        exe = out / (log + (".exe" if os.name == "nt" else ""))
        cmd = [args.cxx, "-O3", "-std=c++20", "-fopenmp", "-Wall", "-Wextra",
               "-Werror", "-pedantic", "-march=native"]
        if os.name == "nt":
            cmd.append("-static")
        if name.endswith("hpp"):
            cmd.extend(["-x", "c++", "-DGENERATE"])
        print("Building and running", name, flush=True)
        sp.run([*cmd, str(src/name), "-o", str(exe)], cwd=out, check=True)
        with (out/(log+".log")).open("wb") as f:
            sp.run([str(exe)], cwd=out, check=True, stdout=f, env=env)
    sp.run([sys.executable, "-B", str(src/"check.py")], cwd=out, check=True)
    have = json.loads((out/"counts.json").read_text())
    want = json.loads((src/"expected.json").read_text())
    # Console lines include runtime data. Compare the counts and both binary streams.
    for result in (have, want):
        result["sha256"] = {k:v for k,v in result["sha256"].items() if k.endswith(".dat")}
    if have != want or (out/"multiplicity.log").read_text().splitlines() != [
        "row maximum 4 translation classes 23879184 legal ordered starts 43842960", "PASS"]:
        raise ValueError("replay differs from the reference")
    print("PASS: complete class streams, multiplicities, 89 paired searches and totals")

if __name__ == "__main__":
    main()
