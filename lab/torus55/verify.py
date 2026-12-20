"""Verify row coverage and compare fresh runs with the canonical transcript.

This is a log audit. To check the computation itself rerun the C++ search.
"""
from pathlib import Path
import sys
import hashlib


# Study 1.0.0, published at 83f49ef9086e2f248847ad813bf66282c1318aea.
# Hash canonical integer rows, ordered by index, so split/reordered replays
# and different host line endings can still be compared without ambiguity.
REFERENCE_SHA256 = "ce5da96b4b85ca718fb154693c3e735a2b0dccdff3f541e4d4151535a4c1ee78"
EXPECTED_DEPTHS = (233901893202, 3829286784, 58650499, 2564734, 255411, 29, 3,
                   0, 0, 0, 0, 0, 0, 0)


def require(test, message):
    if not test:
        raise ValueError(message)


def numbered(path, columns):
    for i, line in enumerate(Path(path).read_text(encoding="ascii").splitlines()):
        fields = line.split()
        require(len(fields) == columns and all(s.isdecimal() for s in fields),
                f"{path} invalid row {i + 1}")
        yield tuple(map(int, fields))


def read(paths):
    reps = list(numbered("representatives.txt", 2))
    require(len(reps) == 11863 and len(set(m for m, _ in reps)) == 11863,
            "representative list")
    result = {}
    for file in paths:
        for row in numbered(file, 19):
            i, mask, pairs, tested, small, *levels = row
            require(0 <= i < len(reps) and i not in result, f"duplicate or invalid index {i}")
            base, st = reps[i]
            require(mask == base and mask < 1 << 49 and mask.bit_count() == 18,
                    f"wrong representative {i}")
            require(st > 0 and 98784 % st == 0 and pairs * st == 89 * 98784,
                    f"wrong orbit size {i}")
            require(small <= tested and levels[0] > 0, f"invalid totals {i}")
            for left, right in zip(levels, levels[1:]):
                require(right <= left * 37, f"invalid level transition {i}")
            result[i] = row
    require(len(result) == len(reps), f"only {len(result)} classes")
    return [result[i] for i in range(len(reps))]


def summary(rows):
    data = "".join(" ".join(map(str, r)) + "\n" for r in rows).encode("ascii")
    pairs, tested, small, *levels = [sum(col) for col in list(zip(*rows))[2:]]
    require(pairs == 104137121424, "pair total")
    require(tested == 2906686455 and small == 2905612628, "terminal totals")
    require(tuple(levels) == EXPECTED_DEPTHS, "projection depth totals")
    require(hashlib.sha256(data).hexdigest() == REFERENCE_SHA256, "reference transcript digest")
    print("classes", len(rows))
    print("fixed pairs", pairs)
    print("terminal tests", tested)
    print("union <= 45", small)
    print("union > 45", tested - small)
    print("depths 2..15", *levels)
    print("ordered LF transcript SHA256", hashlib.sha256(data).hexdigest())


if __name__ == "__main__":
    require(not Path("witness.txt").exists(), "inspect witness before proceeding")
    ref = read(["classes.txt"])
    summary(ref)
    if len(sys.argv) > 1:
        for arg in sys.argv[1:]:
            log = Path(arg)
            require(not log.samefile("classes.txt"), "reference supplied as a replay")
            require(not log.with_name("witness.txt").exists(), "witness beside replay log")
        actual = read(sys.argv[1:])
        for i, (x, y) in enumerate(zip(actual, ref)):
            require(x == y, f"different counters in class {i}")
        print("All submitted counters match the reference.")
