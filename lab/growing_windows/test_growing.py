"""Finite checks of the two-prime selection, independent of Lean and PNT+."""
from itertools import combinations
from math import isqrt
from collections import Counter


def pair(values, a, y, c):
    seen = {}
    for p in values:
        assert a < p <= a+y
        key = ((p-a-1)*c//y, p % c)
        assert min(key) >= 0 and max(key) < c
        if key in seen:
            q = seen[key]
            assert c <= p-q and c*(p-q) < y
            return p, q
        seen[key] = p
    return None


def subsets():
    checked = 0
    for y in range(1, 15):
        for c in range(1, isqrt(y)+1):
            for a in range(c):
                for subset in combinations(range(a+1, a+y+1), c*c+1):
                    assert pair(subset, a, y, c)
                    checked += 1
    # Sharp for this collision test. All c^2 pairs are distinct.
    for c in range(1, 50):
        assert pair(range(1, c*c+1), 0, c*c, c) is None
    return checked


def prime_pairs():
    limit = 500000
    flags = bytearray([1])*(limit+1)
    flags[0:2] = b'\0\0'
    for p in range(2, isqrt(limit)+1):
        if flags[p]:
            flags[p*p::p] = bytes((limit-p*p)//p+1)
    cases = Counter()
    for t in [1, 2, 3, 5, 10, 17]:
        d = 4*t+2
        for k in (10000, 31623, 100000, 316228, limit):
            y = k//(d+1)
            assert y >= d+1
            primes = [p for p in range(d*y+1, (d+1)*y+1) if flags[p]]
            for c in range(2, isqrt(len(primes)-1)+1):
                p,q = pair(primes, d*y, y, c)
                assert q+c <= p <= k
                assert (2*t+1)*k <= (2*t+2)*(q-1)
                assert (2*t+2)*c*(p-q) <= p
                cases[t] += 1
    assert len(cases) == 6
    return sum(cases.values())


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    print('Minimal subsets checked:', subsets())
    print('Prime selections checked:', prime_pairs())
