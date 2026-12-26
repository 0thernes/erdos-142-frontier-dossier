"""Check the study, including the growth threshold, with no local build cache."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
MODULES = ["ThreeBandFive", "TwoBandSevenEight", "MultibandBound", "MultibandAsymptotic", "GrowthThresholds"]


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def inventory():
    expected = {x + ".lean" for x in MODULES} | {
        "AXIOMS.txt", "GrowthThresholds.log", "README.md", "lean-toolchain",
        "check_multiband.py", "replay.py", "MultiBandLifts.tex", "MultiBandLifts.pdf",
    }
    for row in (ROOT / "SHA256SUMS").read_text(encoding="utf8").splitlines():
        digest, name = row.split("  ", 1)
        require(name in expected, f"unexpected or duplicate entry {name}")
        expected.remove(name)
        require(hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == digest, f"changed file {name}")
    require(not expected, f"missing from inventory {expected}")


def boundary():
    for A, a, b in ((84, 89624, 100000), (48, 857611, 1000000)):
        require(8 * b**2 <= 11 * a**2, "dimension estimate")
        for u in range(4, 25):
            d = 2 * b**2 * u // a**2 + 1
            Q = A * (4*d + 1) + 1
            require(d <= 2**u, f"dimension at u={u}")
            require((Q**d <= 2**(u**3)) == (u >= 6), f"base at A={A}, u={u}")
    print("Both tests of Q^d fail at 4 and 5 and pass for 6 through 24.", flush=True)


def reports(text):
    return [s.strip() for s in text.splitlines()
            if "depends on axioms:" in s or "does not depend on any axioms" in s]


def build():
    wanted = (ROOT / "lean-toolchain").read_text(encoding="utf8").strip().split(":v")[-1]
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True)
    require(f"version {wanted}," in version or f"version {wanted} " in version, version)
    earlier, later = [], []
    with TemporaryDirectory() as cache:
        env = dict(os.environ, LEAN_PATH=cache)
        for mod in MODULES:
            result = subprocess.run(
                ["lean", "-DwarningAsError=true", "-o", str(Path(cache) / (mod + ".olean")), mod + ".lean"],
                cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                text=True, encoding="utf8",
            )
            print(result.stdout, end="", flush=True)
            result.check_returncode()
            lines = reports(result.stdout)
            for line in lines:
                if line.endswith("does not depend on any axioms"):
                    continue
                names = re.search(r"depends on axioms: \[([^\]]*)\]$", line)
                require(names and set(names[1].split(", ")) <= {"propext", "Quot.sound", "Classical.choice"}, line)
            (later if mod == "GrowthThresholds" else earlier).extend(lines)
    for file, count, actual in (("AXIOMS.txt", 20, earlier), ("GrowthThresholds.log", 9, later)):
        expected = reports((ROOT / file).read_text(encoding="utf8"))
        require(len(set(expected)) == count and actual == expected, f"{file} differs from Lean")
    print(f"Compiled {len(MODULES)} modules and checked {len(earlier) + len(later)} dependency reports.")


if __name__ == "__main__":
    require(__debug__ and not os.environ.get("PYTHONOPTIMIZE"), "Run Python with assertions enabled")
    inventory()
    boundary()
    subprocess.run([sys.executable, "-B", "check_multiband.py"], cwd=ROOT, check=True)
    build()
