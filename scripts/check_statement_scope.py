"""Check the H5 coordinate argument and guard the two external search premises."""
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def mul(g, h):
    x, y, z = g
    u, v, w = h
    return ((x + u) % 5, (y + v) % 5, (z + w + x * v) % 5)


def shear(g):
    x, y, z = g
    return (x, y, (z + 2 * x * y) % 5)


def differences(points):
    return {tuple((b - a) % 5 for a, b in zip(p, q))
            for p, q in zip(points, points[1:])}


def check():
    pts = list(product(range(5), repeat=3))
    require(len(set(map(shear, pts))) == 125, "shear must be a bijection")
    zero = (0, 0, 0)
    counterexample = [zero, (1, 1, 0), (2, 2, 1), (3, 3, 3)]
    require(len(differences(counterexample)) > 1, "the identity map must fail")
    require(differences(list(map(shear, counterexample))) == {(1, 1, 2)}, "wrong image")
    for g in pts:
        directions = set()
        for h in pts:
            orbit = [g]
            for _ in range(5):
                orbit.append(mul(orbit[-1], h))
            require(orbit[-1] == g, (g, h, "closure"))
            steps = differences(list(map(shear, orbit)))
            require(len(steps) == 1, (g, h, "nonconstant differences"))
            if h != zero:
                directions.update(steps)
        require(directions == set(pts) - {zero}, (g, "missing direction"))
    require(43 * 42 * 6 - 15 * 43 * 31 + 63 * 155 == 606, "incidence sum")
    src = (ROOT / "lean/Neon4Erdos142/HeisenbergH5.lean").read_text(encoding="utf-8")
    statement = src.split("theorem h5_exact_42", 1)[1].split(":= by", 1)[0]
    for name in ("no_43_ge11", "no_43_eq10"):
        require("(" + name + " :" in statement, "review the theorem boundary")
        for path in ("README.md", "CLAIMS.md", "docs/STATEMENT_FIDELITY.md",
                     "paper/NEON4_ERDOS142_WHITE_PAPER.md",
                     "paper/NEON4_ERDOS142_WHITE_PAPER.tex"):
            text = (ROOT / path).read_text(encoding="utf-8").replace(r"\_", "_")
            require(name in text, (path, "missing hypothesis", name))
    print("PASS. 15,625 start and multiplier pairs, 124 nonzero directions per point.")
    print("Both search assumptions are documented. The plane searches are separate.")


if __name__ == "__main__":
    check()
