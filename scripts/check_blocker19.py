"""Check a proposed 734-point blocker in affine 3-space over F_19.

Two exhaustive traversals must agree on every line occupancy. No external
packages are needed. This tool supplies finite evidence only.
"""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

Q = 19
F = range(Q)
TARGET = 734
DIRECTIONS = Q**2 + Q + 1
LINES = Q**2 * DIRECTIONS


def check(ok, message):
    if not ok:
        raise ValueError(message)


def parse(data):
    rows = json.loads(data.decode("utf-8-sig"))
    check(type(rows) is list and len(rows) == TARGET, "Expected exactly 734 rows")
    for n, xyz in enumerate(rows, start=1):
        check(type(xyz) is list and len(xyz) == 3, f"Row {n} must contain three coordinates")
        check(all(type(t) is int and t in F for t in xyz),
              f"Row {n} needs integers from 0 through 18")
    points = {tuple(xyz) for xyz in rows}
    check(len(points) == TARGET, "Duplicate point")
    return points


def directions():
    # Normalize the first nonzero coordinate to 1.
    return ([(1, b, c) for b, c in product(F, repeat=2)] +
            [(0, 1, c) for c in F] + [(0, 0, 1)])


def validate_directions(ds):
    # Build the projective directions a second way from all 6,858 vectors.
    normalized = set()
    for v in product(F, repeat=3):
        u = next((x for x in v if x), None)
        if u is not None:
            inv = pow(u, -1, Q)
            normalized.add(tuple((x*inv) % Q for x in v))
    check(len(ds) == len(normalized) == DIRECTIONS and set(ds) == normalized,
          "Missing, repeated or malformed direction")


def projected(points, d):
    # Subtract the unique multiple of d putting the pivot coordinate at 0.
    k = d.index(1)
    return Counter(tuple((x - p[k]*u) % Q for x, u in zip(p, d)) for p in points)


def explicit(points, d):
    # Enumerate all points of each line, starting from the pivot-zero plane.
    a, b, c = d
    k = next(j for j, t in enumerate(d) if t)
    for u, v in product(F, repeat=2):
        origin = [(0, u, v), (u, 0, v), (u, v, 0)][k]
        x, y, z = origin
        hits = sum(((x+t*a) % Q, (y+t*b) % Q, (z+t*c) % Q) in points for t in F)
        yield origin, hits


def measure(points):
    ds = directions()
    validate_directions(ds)
    hist = [0] * (Q + 1)
    first = None
    for d in ds:
        counts = projected(points, d)
        seen = set()
        for start, hits in explicit(points, d):
            check(start not in seen and counts[start] == hits, "Line traversals disagree")
            seen.add(start)
            hist[hits] += 1
            if hits == 0 and first is None:
                first = {"origin": start, "direction": d}
        check(len(seen) == Q*Q and set(counts) <= seen, "Incomplete set of origins")
    n = len(points)
    check(sum(hist) == LINES, "Incorrect line count")
    check(sum(i*z for i, z in enumerate(hist)) == DIRECTIONS*n, "Incidence mismatch")
    check(sum(i*(i-1)*z for i, z in enumerate(hist)) == n*(n-1), "Pair count mismatch")
    return {"points": n, "directions": len(ds), "lines": sum(hist),
            "line_occupancy_histogram": hist, "missed_lines": hist[0],
            "first_missed_line": first, "meets_every_line": hist[0] == 0,
            "accepted_734": n == TARGET and hist[0] == 0}


def evaluate(data):
    points = parse(data)
    result = measure(points)
    result["input_sha256"] = sha256(data).hexdigest()
    result["sorted_points_sha256"] = sha256(bytes(t for p in sorted(points) for t in p)).hexdigest()
    return result


def must_fail(fn, value):
    try:
        fn(value)
    except ValueError:
        return
    raise RuntimeError("A malformed control passed")


def self_test():
    planes = {p for p in product(F, repeat=3) if 0 in p}
    cover = measure(planes)
    check(cover["points"] == 1027 and cover["meets_every_line"] and not cover["accepted_734"],
          "Three coordinate planes must cover all lines without meeting the size target")
    punctured = measure(planes - {(0, 0, 0)})
    check(punctured["missed_lines"] == 324, "Incorrect punctured-plane result")
    check(punctured["first_missed_line"] == {"origin": (0, 0, 0), "direction": (1, 1, 1)},
          "Unexpected first missed line")
    rows = list(product(F, repeat=3))[:TARGET]
    encode = lambda r: json.dumps(r, separators=(",", ":")).encode("ascii")
    trial = evaluate(encode(rows))
    check(not trial["accepted_734"] and trial["missed_lines"] > 0,
          "The first 734 triples do not meet all lines")
    check(trial["missed_lines"] == 6231, "Changed lexicographic control")
    hole = trial["first_missed_line"]
    a, v = hole["origin"], hole["direction"]
    pts = set(rows)
    check(all(tuple((a[j]+t*v[j]) % Q for j in range(3)) not in pts for t in F),
          "Invalid line of failure")
    malformed = [rows[:-1], rows + [(18, 18, 18)], rows[:-1] + [rows[0]]]
    malformed.extend(rows[1:] + [p] for p in
                     [(0, 0), (-1, 0, 0), (19, 0, 0), (False, 0, 0), (0.0, 0, 0), ("0", 0, 0)])
    for bad in malformed:
        must_fail(parse, encode(bad))
    ds = directions()
    must_fail(validate_directions, ds[1:])
    must_fail(validate_directions, ds[1:] + [ds[-1]])
    print(json.dumps({"status": "pass", "directions": DIRECTIONS, "lines_per_case": LINES,
                      "coordinate_planes_missed": cover["missed_lines"],
                      "punctured_planes_missed": punctured["missed_lines"],
                      "lexicographic_734_missed": trial["missed_lines"],
                      "rejected_malformed_controls": len(malformed) + 2}, indent=2))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    group = ap.add_mutually_exclusive_group(required=True)
    group.add_argument("--self-test", action="store_true")
    group.add_argument("--candidate", type=Path, help="JSON array of 734 distinct integer triples")
    opts = ap.parse_args()
    if opts.self_test:
        self_test()
        return 0
    try:
        data = opts.candidate.read_bytes()
        result = evaluate(data)
    except (OSError, ValueError, RecursionError) as exc:
        ap.error(str(exc))
    print(json.dumps(result, indent=2))
    return 0 if result["accepted_734"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
