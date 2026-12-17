"""Independent small-instance checks and an endpoint stress test."""
from pathlib import Path
from itertools import combinations
import sys

def calculate(k, n):
    progressions = [sum(1 << (a+j*d) for j in range(k))
                    for d in range(1, (n-1)//(k-1)+1)
                    for a in range(n-(k-1)*d)]
    result = [0]
    for size in range(1,n+1):
        best = None
        for points in combinations(range(n),size):
            mask = sum(1 << i for i in points)
            if any(mask & p == p for p in progressions):
                continue
            moment = sum(2*i+1 for i in points)
            if best is None or moment < best:
                best = moment
        if best is None:
            break
        result.append(best)
    return result

def run():
    if not __debug__:
        raise RuntimeError("Run without optimization")
    summary = ["k\tn\trank\tmoments_by_size_from_zero"]
    steps = tiles = misses = cuts = total = 0
    for k in range(3,7):
        costs = [[0]]+[calculate(k,n) for n in range(1,17)]
        rank = [len(c)-1 for c in costs]
        for n in range(1,17):
            R = rank[n]
            summary.append(f"{k}\t{n}\t{R}\t"+','.join(map(str,costs[n])))
            for h,M in enumerate(costs[n][1:],1):
                total += 1
                assert h*h <= M and R*M <= n*h*h
                for m in range(1,n+1):
                    q = n//m
                    t = m*h//R
                    assert 2*t*q*h <= M+t*(t+1)*q*rank[q]
                    cuts += 1
                    if m*m <= n and m*m*rank[q] <= (m+1)*R:
                        assert m*n*h*h <= m*R*M+5*n*R*R
                        tiles += 1
                for a in range(1,n):
                    if h <= rank[a]:
                        assert rank[a]*M <= a*h*h
                    for C in range(2,9):
                        if R <= C*h and C*h+R <= C*R and C*(n-a) <= a:
                            # Test at the strongest possible REAL tolerance p/(p+1)
                            # by comparing the normalized moment with the density ratio.
                            assert rank[a]*M <= a*h*h
                            steps += 1
                            misses += h>rank[a]
    # Exercise the other branch on abstract monotone integer counts.
    # These are arithmetic test vectors, not claims about actual ranks.
    stress = 0
    for C in range(2,9):
        for a in range(C,33):
            for q in range(1,a//C+1):
                for R in range(2,a+q+1):
                    # Largest possible h at the upper margin, then the largest S<h.
                    h = (C-1)*R//C
                    if C*h < R or h < 2:
                        continue
                    S = h-1
                    assert (a+q)*S <= a*R
                    stress += 1
    assert stress and steps and tiles
    out = Path(__file__).with_name('finite.tsv')
    table = '\n'.join(summary)+'\n'
    if sys.argv[1:] == ['--write']:
        out.write_bytes(table.encode())
    assert out.read_bytes()==table.encode()
    print(f"{total} feasible positive sizes, {cuts} cuts, {tiles} tile bounds, {steps} density steps")
    print(f"{misses} infeasible shorter sizes, {stress} abstract infeasible-branch checks")

if __name__=='__main__':
    run()
