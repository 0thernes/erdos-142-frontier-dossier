"""Exact replay of the rounded tower. Run python -I -B replay.py from a clone."""
from array import array
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import zlib

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "tower_envelope_record"
REF = "fab9ee77e4d573e609a192df8a5cd163abf9485d6402b02735f5df3334ef2d58"
ALT = "4a15feda8d085e2e1f78ac0b2d57bbe4471ef29417265f4a095e507c221f57b8"
COUNT = 32769 * 129
B, LO, HI = 58050965000, 58050965926, 58050965981
# Input programs from e52dabbacd22782c5bf421cac292022013ad6ee9.
SOURCES = {
    "generate.py": "397365e53838ab1b3cb0211cd1e6c18fdba137de1332f162a1b51f013010743d",
    "check.py": "9dfe1c837cb721312880e09944fc828601e84f49580e28b4ca4cbf64f8f6097b",
    "mass.py": "2cc12e70ba673c4748afe2538b59976da5bcf547eee75e937c9268a4c0c67a9b",
    "dual.py": "a53170251fbf65340c60514116ee69f620e58b7a29801b3a16acbcbbeb8f3d20",
    "independent_dual.py": "539d6106da186b59bf4ca532853be8284bc3b5edd137ef9489da659d2ab39fa5",
}


def require(ok, why):
    if not ok:
        raise ValueError(why)


def pinned(path, expected, text=False):
    raw = path.read_bytes()
    if text:
        raw = raw.replace(b"\r\n", b"\n")
    require(hashlib.sha256(raw).hexdigest() == expected, "digest mismatch for " + path.name)
    return raw


def unpack(ref, shifts):
    w = array("Q", ref)
    if sys.byteorder != "little":
        w.byteswap()
    require(w.itemsize == 8 and len(w) == len(shifts) == COUNT, "shape")
    require(max(shifts) <= 5, "out of range delta")
    result = array("Q", (x + y - 1 for x, y in zip(w, shifts, strict=True)))
    if sys.byteorder != "little":
        result.byteswap()
    require(hashlib.sha256(result).hexdigest() == ALT, "reconstruction")
    return result.tobytes()


def margins(rows, lower, upper):
    left, right = [], []
    for i, j, m, big_m, r, s, u, v, x, y, _ in rows:
        left.append(((r + x) * 10**8 - (lower - B) * 1000 * big_m - lower * u, i, j))
        right.append(((upper - B) * 1000 * m + upper * v - (s + y) * 10**8, i, j))
    return min(left), min(right)


def run(tmp, cached, quick):
    for name, key in SOURCES.items():
        (tmp / name).write_bytes(pinned(BASE / name, key, True))
    cert = pinned(HERE / "Rounded.lean", "4345c0c7572e733d2bc758d7ebc87ccaed1ce380b93e9c2913816b1fb83f706e", True)
    (tmp / "Rounded.lean").write_bytes(cert)
    shifts = zlib.decompress(pinned(HERE / "delta.zlib",
        "b2be9b7aa8a3908526a87b4d07094b38f7f1874d4d18ede7ba88f13949fe7233"))
    rows = [tuple(map(int, s.split(","))) for s in re.findall(r"⟨([0-9, -]+)⟩", cert.decode())]
    require(len(rows) == 514 and len(shifts) == COUNT and min(shifts) == 0 and max(shifts) == 5, "inputs")
    require(margins(rows, LO, HI) == ((745150714902, 0, 64), (1080770501223, 0, 64)), "slacks")
    require(margins(rows, LO+1, HI-1) == ((-3750879487329, 21568, 21632),
                                         (-803850534020, 26816, 26880)), "grid obstructions")
    print("PASS inputs, table arithmetic and both failed inward moves", flush=True)
    if quick:
        return
    lean = ["lean", "+leanprover/lean4:v4.35.0", "-s65536", "-j1", "-DwarningAsError=true", "Rounded.lean"]
    result = subprocess.run(lean, cwd=tmp, env=dict(os.environ, LEAN_PATH=str(tmp)),
                            capture_output=True, encoding="utf8")
    print(result.stdout + result.stderr, end="", flush=True)
    result.check_returncode()
    deps = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", result.stdout)
    require(len(deps) == cert.count(b"#print axioms") == 17, "axiom reports")
    for theorem, names in deps:
        require(set(names.split(", ")) <= {"", "propext", "Classical.choice", "Quot.sound"}, theorem)
    sys.path.insert(0, str(tmp))
    import check, dual, generate, independent_dual as other, mass
    for mod in (check, dual, generate, other, mass):
        require(Path(mod.__file__).resolve().parent == tmp, "module conflict")
    require(check.HASH == generate.HASH == other.HASH == REF, "reference pins")
    if not cached:
        cached = tmp / "base.bin"
        generate.generate(cached)
    data = unpack(pinned(cached, REF), shifts)
    path = tmp / "rounded.bin"
    path.write_bytes(data)
    print("PASS reconstructed witness", ALT, flush=True)
    # Separate in-memory parameters for the second study. No source file changes.
    check.HASH = ALT
    check.corner_bounds()
    w = check.read_witness(path)
    _, _, actual = dual.build(w, list(mass.scan(w)))
    require(actual == rows, "primary calculation disagrees with Lean")
    print("PASS primary replay of all 514 rows", flush=True)
    other.HASH, other.LO, other.HI = ALT, LO, HI
    other.LO_DIFF, other.HI_DIFF = 1000 * (LO - B), 1000 * (HI - B)
    sys.argv = ["independent_dual.py", str(path), str(tmp / "Rounded.lean")]
    other.main()
    print("PASS full replay and Lean certificate")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--reference", type=Path, help="use a saved, hash-checked nine-step witness")
    group.add_argument("--check", action="store_true", help="only check inputs and table arithmetic")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(dir=HERE) as directory:
        run(Path(directory).resolve(), args.reference, args.check)
