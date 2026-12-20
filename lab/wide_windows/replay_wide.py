"""Extend the pinned scale_limits build with the two growing-range theorems."""
from pathlib import Path
import argparse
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

    def with_growing(options):
        modules, targets = get_sources(options)
        if list(modules)[-1] != "Sharp":
            raise RuntimeError("Review the upstream module order before extending it.")
        modules["Growing"] = options.lab.resolve() / "growing_windows" / "Growing.lean"
        for name in ("WindowNet", "WindowCost", "Wide"):
            modules[name] = HERE / (name + ".lean")
        modules["Statement"] = HERE / "Statement.lean"
        return modules, sorted(set(targets) | {"Mathlib.Analysis.SpecialFunctions.Log.Basic"})

    base.sources = with_growing
    base.THEOREMS += ("ScaleGrowth.growing_comparison", "ScaleGrowth.sharp_growing_windows")
    base.THEOREMS += (
        "ScaleGrowth.WindowNet.reciprocal_net",
        "ScaleGrowth.net_comparison",
        "ScaleGrowth.wide_comparison",
        "ScaleGrowth.sharp_wide_windows",
    )
    # The base audit imports Sharp in a new process. Load the new declarations
    # too and still let the original exact-name and axiom-set checks run.
    run = base.run

    def with_audit(cmd, cwd, env=None):
        if cmd[-1] == "Audit.lean":
            audit = Path(cwd) / "Audit.lean"
            source = audit.read_text(encoding="utf8")
            if not source.startswith("import Sharp\n"):
                raise RuntimeError("Unexpected audit template.")
            audit.write_text("import Growing\nimport Wide\n" + source, encoding="utf8")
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
