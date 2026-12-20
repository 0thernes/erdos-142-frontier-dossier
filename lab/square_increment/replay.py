"""Rebuild the sliding estimate with its pinned interval definitions."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
SOURCES = (
    (HERE.parent / "power_residual" / "Interval.lean",
     "1f521d63f95b61cfcb9ac29403f62e88fc91bf184466cb9ca933c5507663bc71",
     ("Defect142.almost", "Defect142.rk_pos")),
    (HERE / "Sliding.lean",
     "1d207db4440bb1fa9cfb8815dbba632083028735b68b645bda0cd9e7f0aa7629",
     ("Sliding142.cap", "Sliding142.sliding_bound")),
)


def check_sources():
    for source, pin, _ in SOURCES:
        if hashlib.sha256(source.read_bytes()).hexdigest() != pin:
            raise ValueError(f"Source mismatch for {source.name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mathlib", type=Path)
    parser.add_argument("lean", nargs="?", default="lean")
    args = parser.parse_args()
    lib = args.mathlib.resolve()
    check_sources()
    version = subprocess.check_output([args.lean, "--version"], text=True).strip()
    revision = subprocess.check_output(["git", "-C", str(lib), "rev-parse", "HEAD"], text=True).strip()
    if "version 4.35.0," not in version or revision != MATHLIB:
        raise ValueError("Lean or Mathlib revision mismatch")
    subprocess.run(["git", "-C", str(lib), "diff", "--quiet", "HEAD", "--"], check=True)
    print(version, revision, flush=True)
    with tempfile.TemporaryDirectory() as temp:
        roots = [lib, *sorted((lib / ".lake/packages").iterdir())]
        paths = [p / ".lake/build/lib/lean" for p in roots if p.is_dir()]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [temp, *paths])), LEAN_NUM_THREADS="1")
        for source, pin, names in SOURCES:
            raw = source.read_bytes()
            if hashlib.sha256(raw).hexdigest() != pin:
                raise ValueError(f"Source changed before compilation of {source.name}")
            (Path(temp) / source.name).write_bytes(raw)
            result = subprocess.run(
                [args.lean, "-j1", "-DwarningAsError=true", "-o", source.stem + ".olean", source.name],
                cwd=temp, env=env, capture_output=True, encoding="utf8")
            print(result.stdout, result.stderr, flush=True)
            expected = [f"'{x}' depends on axioms: [propext, Classical.choice, Quot.sound]" for x in names]
            if result.returncode or result.stderr or result.stdout.splitlines() != expected:
                raise ValueError(f"Unexpected Lean result for {source.name}")
    print("Verified 2 modules and 4 dependency reports. Fourier argument outside scope.")


if __name__ == "__main__":
    main()
