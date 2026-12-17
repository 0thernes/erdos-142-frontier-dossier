# SPDX-License-Identifier: Apache-2.0
"""Compare the independent pair criterion with the best isolated host."""
from itertools import combinations
from compare import bits, solve, require

def direct(n):
    # Deliberately do not use the branch search or its edge construction.
    triples = {frozenset((i, j, 2*j-i)) for i in range(n) for j in range(i+1, n)
               if 2*j-i < n}
    free = []
    for mask in range(1 << n):
        s = frozenset(i for i in range(n) if (mask >> i) & 1)
        if not any(t <= s for t in triples):
            free.append(s)
    b = max(map(len, free))
    pairs = {p:max(len(s) for s in free if set(p) <= s)
             for p in combinations(range(n), 2) if p[1]-p[0] <= 2}
    res = []
    for a in range(n-2):
        edge = frozenset(range(a,a+3))
        t = min(pairs[p] for p in combinations(range(a,a+3),2)) - 2
        avoid = triples - {edge}
        isolated = max(len(s) for s in free if s.isdisjoint(edge) and
                       not any(p <= s | edge for p in avoid))
        res.append((isolated,t))
    return b, sum(len(s)==b for s in free), res

def main():
    print('n b maxima isolated cutoff b-cutoff')
    gains, deficits = [], []
    for n in range(3,39):
        b, m, values, records = solve(n)
        iso, t = values[3], values[5]
        if n <= 16:
            require(direct(n) == (b,m,[(r[3],r[5]) for r in records]), n)
        if t > iso:
            gains.append(n)
        if b-t > 2:
            deficits.append(n)
        require(2 <= b-t <= 3, n)
        print(n,b,m,iso,t,b-t)
        if n == 15:
            a = next(i for i,r in enumerate(records) if r[5] == t)
            print('block',a,a+1,a+2)
            for pair,w in zip(combinations(range(a,a+3),2), records[a][8]):
                print('pair',*pair,'extension',*bits(w))
    print('strict gains over isolation',len(gains),*gains)
    print('deficit exceeds two',len(deficits),*deficits)
    print('direct subset comparison for every block, n=3..16 passed')

if __name__ == '__main__':
    main()
