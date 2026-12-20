"""Build the scalar input and the two finite layer modules from fresh sources."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
NAMES = ("gram", "local_mul", "mul_move", "orthogonal", "raw")


def verify_reports(lines):
    expected = [
        f"'BernoulliLayers.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        for name in NAMES
    ]
    if lines != expected or lines != (HERE / "axioms.txt").read_text(encoding="utf8").splitlines():
        raise ValueError("Expected exactly five standard-axiom reports for the layer lemmas")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, required=True)
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    ml = args.mathlib.resolve()
    if subprocess.check_output(["git", "-C", ml, "rev-parse", "HEAD"], text=True).strip() != MATHLIB:
        raise ValueError("Wrong Mathlib revision")
    libs = [ml / ".lake/build/lib/lean", *sorted((ml / ".lake/packages").glob("*/.lake/build/lib/lean"))]
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [work, *libs])),
                   ELAN_TOOLCHAIN="leanprover/lean4:v4.35.0")
        if "version 4.35.0," not in subprocess.check_output(
                [args.lean, "--version"], env=env, text=True, cwd=work):
            raise ValueError("Use Lean 4.35.0")
        reports = []
        for path in [HERE.parent / "sharp_copies/Window.lean", HERE / "Basis.lean", HERE / "Jacobi.lean"]:
            data = path.read_bytes()
            if path.name == "Window.lean" and sha256(data).hexdigest() != (HERE / "window.sha256").read_text().strip():
                raise ValueError("Scalar input changed")
            (work / path.name).write_bytes(data)
            output = subprocess.run([args.lean, "-j1", "-DwarningAsError=true", "-o",
                                     path.stem + ".olean", path.name], cwd=work, env=env,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf8")
            print(output.stdout, end="", flush=True)
            output.check_returncode()
            if not (work / (path.stem + ".olean")).is_file():
                raise RuntimeError(path.name)
            if path.name != "Window.lean":
                reports.extend(output.stdout.splitlines())
        verify_reports(reports)
        print("PASS. Three source files rebuilt. Five Bernoulli dependency reports matched.")


if __name__ == "__main__":
    main()
