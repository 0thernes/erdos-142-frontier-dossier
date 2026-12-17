"""Independent checks for the order-16 correction. Python 3.10+, standard library.
No downloads or writes. Pass both checkout paths for comparison with both sources.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
U = range(16)


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def sha(s):
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def input_block(text, i):
    start, end = f"-- BEGIN input {i}\n", f"\n-- END input {i}\n"
    require(text.count(start) == text.count(end) == 1, "incorrect block markers")
    return text.split(start)[1].split(end)[0]


def bindings(proof, dossier, atlas):
    sources = {}
    blocks = [input_block(proof, i) for i in range(4)]
    if dossier:
        src = (dossier / "lean/Neon4Erdos142/Extraspecial3APEscape.lean").read_text("utf-8")
        require(src.count(blocks[0]) == 1, "Dossier law text differs")
        maker = src.split("def mkFinGroup16 ", 1)[1].split("private def invBySearch16", 1)[0]
        require("  mul := mul\n" in maker, "Dossier multiplication binding changed")
        for label in ("SG16_3", "D8cpZ4"):
            expr = rf"^def G16_{label}\s+: FinGroup 16 := mkFinGroup16 m_{label}\s"
            require(len(re.findall(expr, src, re.M)) == 1, f"Dossier binding {label}")
        sources["Dossier laws"] = sha(blocks[0])
    if atlas:
        src = (atlas / "lean/NonAbelianOrder16Defs.lean").read_text("utf-8")
        for n, block in enumerate(blocks[1:], 1):
            require(src.count(block) == 1, f"Atlas input {n} differs")
        theorems = (atlas / "lean/NonAbelianOrder16Atlas.lean").read_text("utf-8")
        for label, val in (("Pauli", 10), ("C4xC2semiC2", 12)):
            require(f"def G_{label} : Group16 := ⟨G_{label}Mul⟩" in src, f"Atlas binding {label}")
            for k, alpha in ((3, 8), (4, val)):
                decl = f"theorem exact_alpha{k}_G_{label} : ExactAlpha{k} G_{label} {alpha} :="
                require(decl in theorems, f"Atlas statement {label} k={k}")
        sources["Atlas constants and tables"] = [sha(b) for b in blocks[1:]]
    return sources


def atlas_table(proof, i):
    lines = input_block(proof, i).splitlines()[2:]
    require(len(lines) == 16, "Atlas row count")
    table = []
    for n, row in enumerate(lines):
        prefix = f"  | {n if n < 15 else '_'} => match b.val with "
        values = [int(j) for j in re.findall(r"=> f(\d+)", row)]
        expect = " ".join(f"| {k if k < 15 else '_'} => f{v}" for k, v in enumerate(values))
        require(row == prefix + expect and sorted(values) == list(U), "malformed Atlas row")
        table.append(values)
    return table


def decode(i):
    return i // 4, i // 2 % 2, i % 2


def table(kind):
    rows = []
    for u in U:
        i, b, t = decode(u)
        row = []
        for v in U:
            j, e, s = decode(v)
            if kind == "labelled":
                x, z = i + j + 2*t*e, t ^ s
            elif kind == "centralProduct":
                x, z = i + (-1)**b * j + 2*t*s, t ^ s
            elif kind == "third":
                x, z = i + j, t ^ s ^ ((i % 2)*e)
            else:
                raise ValueError(kind)
            row.append(4*(x % 4) + 2*(b ^ e) + z)
        rows.append(row)
    return rows


def verify_map(proof, name, a, b):
    def perm(n):
        parts = proof.split(f"def {n} (x : E16) : E16 :=\n  match x.val with\n  ")
        require(len(parts) == 2, n + " definition")
        line = parts[1].splitlines()[0]
        result = list(map(int, re.findall(r"=> (\d+)", line)))
        require(sorted(result) == list(U), n + " permutation")
        require(line == " ".join(f"| {i if i < 15 else '_'} => {v}" for i, v in enumerate(result)), n)
        return result
    f, g = perm(name), perm(name + "Inv")
    require(all(g[f[x]] == f[g[x]] == x for x in U), name + " inverse")
    require(all(f[a[x][y]] == b[f[x]][f[y]] for x in U for y in U), name + " products")
    if name == "toD8":
        words = []
        for x in U:
            i, bit, t = decode(x)
            value = 0
            for factor in [1] * i + [2] * bit + [b[4][1]] * t:
                value = b[value][factor]
            words.append(value)
        require(words == f, "article normal form")
        tex = (HERE / "Order16Correction.tex").read_text("utf-8")
        require(r"c^i h^b(rc)^t" in tex and ",".join(map(str, f)) in tex.replace(r"\ ", ""),
                "article permutation")


def census(a, centre, alpha4):
    for x in U:
        require(sorted(a[x]) == list(U) and a[0][x] == a[x][0] == x, "group row")
        require(any(a[x][y] == a[y][x] == 0 for y in U), "two-sided inverse")
        require(all(a[a[x][y]][z] == a[x][a[y][z]] for y in U for z in U), "associativity")
    require(centre == [x for x in U if all(a[x][y] == a[y][x] for y in U)], "wrong centre")
    answer = {"centre": centre, "central_squares": [a[x][x] for x in centre]}
    for k in (3, 4):
        edges = set()
        for x in U:
            for step in U:
                y, bits = x, 0
                for _ in range(k):
                    bits |= 1 << y
                    y = a[y][step]
                if bits.bit_count() == k:
                    edges.add(bits)
        counts = [0] * 17
        for mask in range(1 << 16):
            if all((mask & edge) != edge for edge in edges):
                counts[mask.bit_count()] += 1
        maximum = max(i for i in range(17) if counts[i])
        require((len(edges), maximum) == ((64, 8) if k == 3 else (16, alpha4)), f"wrong k={k} values")
        answer[str(k)] = dict(edges=len(edges), maximum=maximum, maximizers=counts[maximum])
    return answer


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--dossier", type=Path, help="root of erdos-142-frontier-dossier")
    ap.add_argument("--atlas", type=Path, help="root of erdos-142-atlas")
    args = ap.parse_args()
    proof = (HERE / "Order16Correction.lean").read_text("utf-8")
    if args.dossier is None:
        args.dossier = next((p for p in HERE.parents if
                            (p / "lean/Neon4Erdos142/Extraspecial3APEscape.lean").is_file()), None)
    evidence = bindings(proof, args.dossier, args.atlas)
    one, two, three = (table(n) for n in ("labelled", "centralProduct", "third"))
    verify_map(proof, "toD8", one, two)
    verify_map(proof, "toPauli", one, atlas_table(proof, 2))
    verify_map(proof, "toThird", three, atlas_table(proof, 3))
    print(json.dumps(dict(lean_sha256_lf=sha(proof), source_blocks_checked=evidence,
                          product_comparisons=3*16*16,
                          labelled=census(one, [0, 4, 8, 12], 10),
                          centralProduct=census(two, [0, 1, 8, 9], 10),
                          third=census(three, [0, 1, 8, 9], 12)), indent=2))


if __name__ == "__main__":
    main()
