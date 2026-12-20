"""Extend the pinned scale_limits build with the prime-grid theorem.
Adapted from the Dossier lab/growing_windows/replay_growing.py."""
from pathlib import Path
import argparse
import re
import sys

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lab", type=Path, default=HERE.parent)
    parser.add_argument("--mathlib", type=Path, required=True)
    parser.add_argument("--pnt", type=Path, required=True)
    parser.add_argument("--arch", type=Path, required=True)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--scratch", type=Path)
    parser.add_argument("--cache-overlay", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--cache-targets", action="store_true")
    mode.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    args.growth_dir = args.lab.resolve() / "scale_growth"
    args.limits_dir = args.lab.resolve() / "scale_limits"
    sys.path.insert(0, str(args.limits_dir))
    import replay as base

    # Keep the original six-source study byte-stable. Reuse its validation,
    # scratch directory, compiler flags and dependency ordering in this process.
    get_sources = base.sources

    def with_grid(options):
        modules, targets = get_sources(options)
        if list(modules)[-1] != "Sharp":
            raise RuntimeError("Review the upstream module order before extending it.")
        # These five modules form a fixed chain above Sharp. Validate that
        # assumption even in --check-only and --cache-targets modes.
        parent = "Sharp"
        for name in ("Coins", "Chain", "Comparison", "Wide", "Statement"):
            source = HERE / f"{name}.lean"
            text = source.read_text(encoding="utf-8")
            imports = re.findall(r"^[ \t]*(?:(?:public|meta) )*import[ \t]+([^\n]+)", text, re.M)
            if [x.strip() for x in imports] != [parent]:
                raise RuntimeError(f"Review imports in {source.name}, expected only {parent}.")
            modules[name] = source
            parent = name
        return modules, targets

    base.sources = with_grid
    base.THEOREMS += tuple("ScaleGrowth.Wide." + name for name in (
        "coin_cost", "grid_of_primes", "comparison", "interval_grid",
        "uniform_comparison", "sharp_real_windows", "sharp_linear_windows",
    ))
    # The base audit imports Sharp in a new process. Load the new declarations
    # too and still let the original exact-name and axiom-set checks run.
    run = base.run

    def with_audit(cmd, cwd, env=None):
        if cmd[-1] == "Audit.lean":
            audit = Path(cwd) / "Audit.lean"
            source = audit.read_text(encoding="utf8")
            if not source.startswith("import Sharp\n"):
                raise RuntimeError("Unexpected audit template.")
            audit.write_text("import Wide\n" + source, encoding="utf8")
        output = run(cmd, cwd, env)
        if cmd[-1] == "Audit.lean":
            saved = (HERE / "axioms.txt").read_text(encoding="utf8").splitlines()
            if not saved or output.splitlines()[-len(saved):] != saved:
                raise RuntimeError("The recorded dependency reports differ from the fresh replay.")
        return output

    base.run = with_audit
    base.replay(args)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf8")
    main()
