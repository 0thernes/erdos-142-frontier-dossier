"""Exact rational tests for the grid construction, including uneven splits."""
from fractions import Fraction as F
from itertools import combinations


def test(k, sample):
    def coin(p):
        return F(k*k, p)

    def widen(points, width, base, error, span, steps):
        a, b = coin(points[-1]), coin(points[0])
        assert 0 < b-a <= span
        m = width // (b-a)
        return base+m*a, error, width, steps+[(a, b-a, m)]

    def build(points):
        n = len(points)
        d = points[-1]-points[0]
        if n == 2:
            return F(0), 4*d, 4*d, []
        left = tuple(p for p in points if 2*p <= points[0]+points[-1])
        child = max(left, points[len(left):], key=len)
        out = widen(child, 4*d, *build(child))
        base, error = out[:2]
        assert base <= k*(16*(d.bit_length()-1)+32*F(d, n))
        assert error <= 8*F(d, n)
        return out

    n = len(sample)
    base, error, _, steps = widen(sample, 2*k, *build(sample))
    unit = coin(sample[-1])
    assert base <= k*(16*(k.bit_length()-1)+40*F(k, n))
    assert error <= 8*F(k, n)
    for offset in [0, F(1, 3), unit-F(1, 101), unit, 2*k, 7*k+F(17, 31), k**4]:
        z = base+offset
        x = z+8*F(k, n)-base
        w = unit*(x//unit)
        x -= w
        for a, diff, m in reversed(steps):
            j = x//diff
            assert 0 <= j <= m
            w += (m-j)*a+j*(a+diff)
            x -= j*diff
        assert 0 <= x <= error and z <= w <= z+8*F(k, n)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Tests require assertions")
    count = 0
    for k in range(2, 19):
        interval = range((k+1)//2, k+1)
        for size in range(2, len(interval)+1):
            for sample in combinations(interval, size):
                test(k, sample)
                count += 1
    for sample in [(512, 513, 514, 515, 999), (512, 513, 1022, 1024),
                   (512, 513, 514, 701, 702, 703, 1024), (521, 523, 541, 997, 1009)]:
        test(1024, sample)
        count += 1
    print(f"Sets checked: {count}")
    print(f"Rational targets checked: {7*count}")
