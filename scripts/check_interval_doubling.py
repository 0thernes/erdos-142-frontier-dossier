"""Run the interval-doubling studies independently from the Lean core."""
import argparse
import hashlib
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LAB = ROOT / "lab"
# Directory, finite program, stored data, number of new dependency reports.
STUDIES = {
    "block_duplication": ("check.py", "checks.json", 9),
    "shift_pair": ("check.py", "checks.json", 8),
    "layer_control": ("finite.py", "controls.json", 6),
    "constraint_deletion": ("finite.py", "finite.tsv", 7),
}
SOURCES = {
    "block_duplication": ("Triangle.lean", "Blocks.lean", "Transfer.lean"),
    "shift_pair": ("Triangle.lean", "ShiftPair.lean"),
    "layer_control": ("Control.lean",),
    "constraint_deletion": ("Layers.lean",),
}
STD = {"block_duplication", "shift_pair"}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def validate(directory, expected):
    manifest = directory / "SHA256SUMS"
    seen = set()
    for row in manifest.read_text(encoding="utf-8").splitlines():
        val, name = row.split("  ", 1)
        path = directory / name
        require(name == path.name and name not in seen and path.is_file()
                and not path.is_symlink(), f"Invalid manifest entry {name}")
        require(hashlib.sha256(path.read_bytes()).hexdigest() == val,
                f"Hash mismatch for {name}")
        seen.add(name)
    require(set(expected) <= seen, "Missing required payload")
    require(seen == {p.name for p in directory.iterdir() if p.is_file()
                     and p.suffix not in {".olean", ".ilean", ".log", ".aux", ".out"}
                     and p.name != manifest.name}, f"Incomplete inventory for {directory.name}")
    require((directory / "lean-toolchain").read_text().strip() ==
            "leanprover/lean4:v4.35.0", "Unexpected Lean toolchain")
    if directory.name in STD:
        require((directory / "Triangle.lean").read_bytes() ==
                (LAB / "triangle_criterion" / "Triangle.lean").read_bytes(),
                "Check the pinned copy against the original Triangle dependency")
    return seen


def replay(name, mode):
    finite, table, count = STUDIES[name]
    directory = LAB / name
    files = validate(directory, [*SOURCES[name], "Statements.lean", finite, table, "verify.py", "paper.pdf",
                                 "paper.tex", "README.md", "lean-toolchain"])
    with tempfile.TemporaryDirectory(prefix="interval-") as tmp:
        temp = Path(tmp)
        for filename in files | {"SHA256SUMS"}:
            shutil.copyfile(directory / filename, temp / filename)
        full = mode == "all" or (mode == "std" and name in STD)
        target = "verify.py" if full else finite
        print(f"{name} / {target}", flush=True)
        result = subprocess.run([sys.executable, "-B", target], cwd=temp,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        output = result.stdout.decode("utf-8", errors="replace")
        print(output, flush=True)
        result.check_returncode()
        require("PASS" in output, f"Missing success output for {name}")
        require((temp / table).read_bytes() == (directory / table).read_bytes(),
                f"Finite replay changed {table}")
        if full:
            require(output.splitlines().count("PASS both independent statement checks") == 1,
                    f"Missing or repeated statement verification for {name}")
            reports = [line for line in output.splitlines()
                       if "depends on axioms:" in line and not line.startswith("'Triangle.")]
            require(len(reports) == count, f"Unexpected declaration count for {name}")
            require("sorryAx" not in output, "Unresolved Lean declaration")
        return count if full else 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("finite", "std", "all"), default="finite",
                        help="Finite tests for all four, plus optional Lean verification")
    args = parser.parse_args()
    checked = sum(replay(n, args.mode) for n in STUDIES)
    types = {"finite": 0, "std": 4, "all": 8}[args.mode]
    print(f"PASS {types} separately stated Lean examples")
    print(f"PASS four finite replays and {checked} new Lean dependency reports")


if __name__ == "__main__":
    main()
