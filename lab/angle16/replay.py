"""Replay the five Lean modules and independently test the finite length calculation."""
import importlib.util
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
MODULES = ("DigitColor", "Window", "Block", "Steps", "Audit")
NAMES = """mono_constant color_lt pigeonhole rank_one feasible uniform_witness
length_needed dyadic_count dyadic_length level1024 level4096 squareRoot
indicator_product mass_nonneg block_bound partition_bound six_sites
shade_lt short_step every_length step_needed step4096
endpoint no_tag_failure no_score_failure too_long""".split()


def check(condition, label):
    if not condition:
        raise AssertionError(label)


def finite():
    spec = importlib.util.spec_from_file_location("screen", HERE / "screen.py")
    screen = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(screen)
    # Enumerate every integer in small boxes. Use squared distances to
    # the half-block centers, not the recursive concave score.
    boxes = sites = triples = short = prefixes = 0
    for b in range(1, 12):
        for d in range(1, 9):
            size = (2*b)**d
            if size > 300:
                break
            boxes += 1
            sites += size
            labels = []
            hist = {}
            k = screen.colors(b, d)
            for x in range(size):
                digits = [(x // ((2*b)**i)) % (2*b) for i in range(d)]
                tags = tuple(u >= b for u in digits)
                radius = sum((2*(u % b) - b + 1)**2 for u in digits)
                label = (tags, radius)
                labels.append(label)
                hist[label] = 1 + hist.get(label, 0)
                check(len(hist) <= k and k*max(hist.values()) >= x+1, "prefix average")
                prefixes += 1
            for y in range(size):
                for delta in range(1, min(y+1, size-y)):
                    triples += 1
                    check(not labels[y-delta] == labels[y] == labels[y+delta], "monochromatic")
            # Also test crossings of block boundaries in three consecutive copies.
            periodic = [(a//size % 2, labels[a % size]) for a in range(3*size)]
            for delta in range(1, size+1):
                for x in range(len(periodic)-2*delta):
                    short += 1
                    check(not periodic[x] == periodic[x+delta] == periodic[x+2*delta],
                          "short-step counterexample")
            # Extending the cutoff arbitrarily is invalid. A full period repeats.
            check(periodic[0] == periodic[2*size], "wrong period")
    # Independent exhaustive search on a small grid. For r<=128, p=1,
    # any d>=7 or b>=20 already has K>=r.
    cases = 0
    for r in range(1, 129):
        for q in (1, 2, 3):
            valid = []
            for d in range(1, 7):
                for b in range(1, 20):
                    cap = max(i*(b-1-i) for i in range(b))
                    k = (1 + d*cap) * (2**d)
                    if k**q < r:
                        valid.append(((2*b)**d, b, d, k))
            check(screen.strongest(r, 1, q) == max(valid, default=None), "parameter search")
            valid2 = [(m, b, d, 2*k) for m, b, d, k in valid if (2*k)**q < r]
            check(screen.strongest(r, 1, q, step=True) == max(valid2, default=None), "step search")
            cases += 2
    check(screen.strongest(4096, step=True) == (2097152, 4, 7, 3840), "step 4096")
    check(screen.strongest(2) is None, "strict endpoint")
    check(screen.strongest(2**32, 1, 2) == (110075314176, 12, 8, 61696), "square root")
    check(screen.strongest(64, 2, 1) == (10000000, 5, 7, 3712), "nonunit numerator")
    for args in ((0, 1, 1), (1, 0, 1), (2, 1, -1)):
        try:
            screen.strongest(*args)
        except ValueError:
            continue
        raise AssertionError("accepted invalid arguments")
    print(f"{boxes} boxes, {sites} sites, {prefixes} prefixes, {triples} progressions, "
          f"{short} short-step triples, {cases} parameter comparisons, three invalid inputs rejected.", flush=True)


def replay():
    with TemporaryDirectory(prefix="interval-colors-") as name:
        tmp = Path(name)
        env = dict(os.environ, LEAN_PATH=name, LEAN_NUM_THREADS="1")
        for f in ["lean-toolchain"] + [m+".lean" for m in MODULES]:
            shutil.copyfile(HERE / f, tmp / f)

        def run(*cmd):
            result = subprocess.run(cmd, cwd=tmp, env=env, check=True, stdout=subprocess.PIPE,
                                    encoding="utf8")
            return result.stdout

        version = run("lean", "--version")
        check(re.search(r"version 4\.35\.0\b", version), version)
        for module in MODULES:
            out = run("lean", "-j1", "-DwarningAsError=true", "-o", module+".olean", module+".lean")
            if module != "Audit":
                check(not out.strip(), out)
        expected = []
        for i, n in enumerate(NAMES):
            suffix = "depends on axioms: [propext, Classical.choice, Quot.sound]"
            if n == "dyadic_count":
                suffix = "depends on axioms: [propext, Quot.sound]"
            if i >= 22:
                suffix = "does not depend on any axioms"
            expected.append(f"'IntervalColors.{n}' {suffix}")
        check(out.splitlines() == expected, out)
        print(out, end="", flush=True)
        subprocess.run(["leanchecker", "--fresh", "Audit"], cwd=tmp, env=env, check=True)
        print("Five modules, 26 axiom reports and fresh kernel replay passed.")


if __name__ == "__main__":
    finite()
    replay()
