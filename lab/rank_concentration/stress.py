"""Exact finite stress tests. Python 3.10+, standard library only."""
from itertools import product
from random import Random


def check(test, label):
    if not test:
        raise ValueError(label)


def test_row(f):
    # Entries are integer logarithms. Choose the least global nonnegative C.
    C = max(0, max(2*y-x-z for x,y,z in zip(f,f[1:],f[2:])))
    b = sorted(f, reverse=True)
    checked = 0
    for k in range(1, len(f)-1):
        loc = [i for i, y in enumerate(f) if y >= b[k-1]]
        if min(loc) < k or max(loc) + k >= len(f):
            break
        check(2*(b[k-1] - b[k+1]) <= C*(k+1), (f,k,C))
        checked += 1
    return checked


def main():
    count = sum(test_row(row) for row in product(range(5), repeat=7))
    rng = Random(142)
    generated = 0
    for _ in range(1000):
        C = rng.randint(1, 10)
        peaks = [(rng.randrange(-14, 15), rng.randrange(-50, 51))
                 for _ in range(rng.randrange(1, 8))]
        row = [max(y - C*(x-z)**2 for z,y in peaks) for x in range(-64,65)]
        generated += test_row(row)
    # Parity matters. These extremizers attain the exact constant for each k.
    for k in range(1, 129):
        row = [-(2*x-k%2)**2 for x in range(-202,203)]
        b = sorted(row, reverse=True)
        check(all(k <= i < len(row)-k for i,y in enumerate(row) if y >= b[k-1]),
              "extremizer outside the interior")
        check(2*(b[k-1] - b[k+1]) == 8*(k+1), ("sharpness", k))
    # Two negative controls. The first loses the boundary hypothesis,
    # the second drops curvature at its unique interior maximum.
    for f,C in [([0,-1,-2],0), ([-3,0,-3],0)]:
        b = sorted(f, reverse=True)
        check(2*(b[0]-b[2]) > 2*C, "control failed to violate jump")
    # Direct prefix tests with integer weights 2^F, even curvature and an
    # exact reference 2^(-C*j*j/2). Clear all denominators by one shift.
    prefixes = 0
    for offset in range(21):
        f = [max(-(x-offset)**2, -(x+offset)**2-1) for x in range(-110,111)]
        b = sorted(f, reverse=True)
        check(test_row(f) >= 40, "short interior")
        # Truncate only the sorted weights. Every tested numerator uses a
        # prefix of this same list.
        w = [2**(y-b[39]) for y in b[:40]]
        g = [2**(400-j*j) for j in range(1,21)]
        for m in range(1,20):
            check(sum(w[:2*m])*sum(g) <= sum(w)*sum(g[:m]), ("prefix",offset,m))
            prefixes += 1
    print("PASS", 5**7, "exhaustive rows,", count, "eligible jumps")
    print("PASS 1000 seeded envelopes,", generated, "eligible jumps")
    print("PASS 128 exact sharpness cases, 2 negative controls,", prefixes, "prefixes")


if __name__ == "__main__":
    main()
