"""Cross-check the two articles against their published certificates, with no network."""
import argparse
from collections import Counter
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import zlib

HERE = Path(__file__).resolve().parent
LAB = HERE.parents[1] / "lab"
RANK = LAB / "rank_concentration"
TOWER = LAB / "tower_rounded"
BASE = LAB / "tower_envelope_record"
SCALE = 10**11
B, LO, HI = 58050965000, 58050965926, 58050965981


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read(path):
    return path.read_text(encoding="utf-8")


def printed_reports(source, transcript):
    names = re.findall(r"^#print axioms (\S+)", source, re.M)
    actual = re.findall(r"^'([^']+)' (?:depends on axioms|does not depend on any axioms)", transcript, re.M)
    groups = ["PowerEnvelope"] * 5 + ["BandComparison"] * 12
    expected = [f"RoundedTower.{g}.{n}" for g, n in zip(groups, names, strict=True)]
    require(actual == expected and len(set(actual)) == 17, "unexpected tower dependency reports")


def compare(source, tex, readme, shifts, transcript):
    """Recompute all printed minima instead of reading them from replay.py."""
    printed_reports(source, transcript)
    require(len(shifts) == 32769 * 129 and set(shifts) == set(range(6)), "delta shape")
    freq = Counter(shifts)
    require(r"Change & $-1$ & 0 & 1 & 2 & 3 & 4\\" in tex, "delta labels")
    histogram = "Count & " + " & ".join(f"{freq[i]:,}" for i in range(6))
    require(histogram + r"\\" in tex, "delta frequencies")
    require(f"$B_*={B}$, $L={LO}$, $U={HI}$" in tex, "integer constants")
    original = read(BASE / "independent_dual.py")
    low, high = (int(re.search(rf"^{key} = (\d+)$", original, re.M)[1]) for key in ("LO", "HI"))
    for label, left, right in [("Nine integer iterations", low, high), ("Rounded array", LO, HI)]:
        fields = [label, f"0.{left:011}", f"0.{right:011}", str(right-left)]
        require(" & ".join(fields) + r"\\" in tex, f"{label} paper row")
        require("| " + " | ".join(fields) + " |" in readme, f"{label} README row")
    require(re.findall(r"0\.\d{11}", tex.split(r"\boxed", 1)[1].split(r"\]", 1)[0])
            == [f"0.{LO:011}", f"0.{HI:011}"], "boxed conclusion")
    require(low < LO < HI < high and 60 * HI**3 > 11 * SCALE**3, "endpoint comparison")

    rows = re.findall(r"⟨([0-9, -]+)⟩", source)
    require(len(rows) == 514, "band count")
    slacks = {key: [] for key in ("P(L)", "Q(U)", "P(L+1)", "Q(U-1)")}
    start = 0
    for row in rows:
        i, j, m, M, r, s, u, v, x, y, seed = map(int, row.split(","))
        require(start == i < j and m <= M and r <= s, f"band geometry at {i}")
        start = j
        require(1000*m + min(u, v) > 0, f"positivity at {i}")
        require(60000*seed <= 1000*m + v and 1000*M + v <= 11*10**12, f"seed at {i}")
        p = (r+x)*10**8 - (LO-B)*1000*M - LO*u
        q = (HI-B)*1000*m + HI*v - (s+y)*10**8
        for series, val in zip(slacks.values(), (p, q, p-1000*M-u, q-1000*m-v), strict=True):
            series.append((val, i, j))
    require(start == 32768, "last horizontal cell")
    for key, series in slacks.items():
        val, i, j = min(series)
        require((val < 0 if "1" in key else val > 0), f"unexpected sign for {key}")
        printed = f"{val:,}" if val >= 0 else f"$-{abs(val):,}$"
        row = f"${key}$ & {printed} & $[{i},{j})$"
        require(row + r"\\" in tex, f"minimum or cell indices for {key}")
        if val < 0:
            require(f"{i} through {j-1}" in readme, f"obstruction for {key}")


def quick():
    subprocess.run([sys.executable, "-I", "-B", str(TOWER / "replay.py"), "--check"], check=True)
    inputs = [read(TOWER / "Rounded.lean"), read(TOWER / "Rounded.tex"),
              read(TOWER / "README.md"), zlib.decompress((TOWER / "delta.zlib").read_bytes()),
              read(TOWER / "verification.txt")]
    compare(*inputs)
    mutations = [
        (1, "552,767", "552,768", "delta frequencies"),
        (1, "0.58050965926", "0.58050965927", "boxed conclusion"),
        (1, "745,150,714,902", "745,150,714,901", "minimum or cell indices"),
        (2, "26879", "26880", "obstruction"),
        (2, "65981 | 55", "65981 | 54", "README row"),
        (4, ".allDepths'", ".seedThree'", "dependency reports"),
    ]
    for pos, old, new, reason in mutations:
        changed = inputs.copy()
        require(old in changed[pos], f"obsolete control for {reason}")
        changed[pos] = changed[pos].replace(old, new, 1)
        try:
            compare(*changed)
        except ValueError as err:
            if reason not in str(err):
                raise
        else:
            raise ValueError(f"undetected mutation for {reason}")
    print("PASS six delta frequencies, 514 bands, four minima and six rejection tests")
    stress = subprocess.check_output([sys.executable, "-I", "-B", str(RANK / "stress.py")],
                                     encoding="utf-8")
    require(stress.splitlines() == read(RANK / "verification.txt").splitlines()[2:],
            "rank stress output")
    print(stress, end="")


def rank(lib):
    # Reuse the study's checks of Mathlib, Lean, axiom dependencies and transcript.
    subprocess.run([sys.executable, "-I", "-B", str(RANK / "replay.py"), str(lib)], check=True)
    paths = [lib, *sorted((lib / ".lake/packages").iterdir())]
    env = dict(os.environ, LEAN_NUM_THREADS="1",
               LEAN_PATH=os.pathsep.join(str(p / ".lake/build/lib/lean") for p in paths))
    with tempfile.TemporaryDirectory() as temp:
        src = Path(temp) / "RankStatements.lean"
        src.write_text(read(RANK / "Ranks.lean") + "\n" + read(HERE / "RankContracts.lean.in"),
                       encoding="utf-8")
        output = subprocess.check_output(["lean", "-j1", "-DwarningAsError=true", str(src)],
                                         cwd=lib, env=env, encoding="utf-8")
        print(output, end="")
        reports = re.findall(r"^'RankConcentrationContracts\.(\S+)' depends on axioms: \[([^\]]*)\]",
                             output, re.M)
        require(len(reports) == 2 and len({name for name, _ in reports}) == 2, "rank statements")
        for name, axioms in reports:
            require(set(axioms.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, name)


def tower():
    out = subprocess.check_output([sys.executable, "-I", "-B", str(TOWER / "replay.py")],
                                  encoding="utf-8")
    print(out, end="")
    require(out.splitlines() == read(TOWER / "verification.txt").splitlines(), "tower transcript")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, help="also replay both Lean rank statements")
    parser.add_argument("--tower", action="store_true", help="also reconstruct and check every node")
    args = parser.parse_args()
    quick()
    if args.mathlib:
        rank(args.mathlib.resolve(strict=True))
    if args.tower:
        tower()
