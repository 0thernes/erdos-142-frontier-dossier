"""Replay the order study and the common cube ratio criterion from source."""
import argparse
import importlib.util
from pathlib import Path
import shutil
import tempfile

HERE = Path(__file__).resolve().parent


def run(lab, lib, lean):
    order = lab / "order_criterion"
    power = lab / "power_residual"
    spec = importlib.util.spec_from_file_location("order_replay", order / "replay.py")
    base = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(base)
    expected = (order / "axioms.txt").read_text(encoding="utf8")
    expected += (HERE / "axioms.txt").read_text(encoding="utf8")
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        root = Path(tmp)
        base.HERE = root / "order_criterion"
        for src, names in ((order, base.MODULES), (power, base.SUPPORT)):
            dst = root / src.name
            dst.mkdir()
            for name in names:
                shutil.copyfile(src / (name + ".lean"), dst / (name + ".lean"))
        shutil.copyfile(HERE / "Orbit.lean", base.HERE / "Orbit.lean")
        base.MODULES = [*base.MODULES, "Orbit"]
        actual = base.replay(lib, lean)
    if actual != expected or len(actual.splitlines()) != 36:
        raise SystemExit("Unexpected theorem dependency reports")
    print(actual, end="")
    print("Verified 20 modules and 36 dependency reports.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, required=True)
    parser.add_argument("--lean", type=Path)
    parser.add_argument("--lab", type=Path, default=HERE.parent)
    args = parser.parse_args()
    run(args.lab.resolve(), args.mathlib.resolve(), args.lean)
