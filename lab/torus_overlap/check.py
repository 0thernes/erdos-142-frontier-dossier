"""Run with Python 3.10+ alongside Overlap.lean. No optimizer needed."""
import itertools
import re
from pathlib import Path

points = list(itertools.product(range(3), repeat=2))
lines = [t for t in itertools.combinations(range(9), 3)
         if all(sum(points[i][j] for i in t) % 3 == 0 for j in (0, 1))]
source = Path(__file__).with_name("Overlap.lean").read_text(encoding="utf-8")


def require(condition):
    if not condition:
        raise ValueError("failed incidence check")


def value(row, line):
    return sum(row[i] for i in line)


def cap(row):
    return all(value(row, line) < 3 for line in lines)


def main():
    require(len(lines) == 12)
    masks = [p for p in itertools.product(range(2), repeat=9) if cap(p)]
    require(len(masks) == 172)
    for name, profile, floor, bound in [
            ("single", [19]+[18]*8, 54, 14),
            ("double", [19, 19, 17]+[18]*6, 59, 10)]:
        relevant = [t for t in lines if sorted(profile[i] for i in t) == [18, 18, 19]]
        require(len(relevant) == (4 if name == "single" else 6))
        for p in masks:
            score = sum(value(p, t) == 2 for t in relevant)
            if name == "single":
                require(3*p[0]+sum(p[1:]) <= 3+score)
            else:
                require(4*sum(p[:2])+2*p[2]+3*sum(p[3:]) <= 8+2*score)
        text = source.split("def "+name+"Example : Plane :=")[1].split("theorem")[0]
        rows = []
        for multiplicity, bits in re.findall(r"\((\d+), ⟨(.*?)⟩\)", text):
            row = tuple({"true": 1, "false": 0}[x] for x in bits.split(", "))
            require(row in masks)
            rows.extend([row]*int(multiplicity))
        require(len(rows) == 49 and list(map(sum, zip(*rows))) == profile)
        scores = [sum(value(p, t) == 2 for p in rows) for t in relevant]
        unions = [sum(value(p, t) > 0 for p in rows) for t in relevant]
        require(all(u+d == 55 for u, d in zip(unions, scores)))
        require(max(scores) == bound and sum(scores) >= floor)
        require((bound-1)*len(relevant) < floor)
        print(name, "scores", scores, "unions", unions, "columns", profile)
    print("PASS. Checked 512 masks, 172 caps, 12 lines and two 49-row sharpness examples.")


if __name__ == "__main__":
    main()
