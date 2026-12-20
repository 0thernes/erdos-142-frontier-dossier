"""Small exact checks. The proposed asymptotic inequality is outside scope."""
if not __debug__:
    raise SystemExit("Re-run Python without -O to enable all checks")

from itertools import combinations
def free(N):
    triples=[(1<<x)|(1<<(x+d))|(1<<(x+2*d)) for x in range(N) for d in range(1,(N-1-x)//2+1)]
    return [A for A in range(1<<N) if all(A&t!=t for t in triples)]
def count(A,x,a,n):
    return sum(A>>(x+i*a)&1 for i in range(n))
cap=windows=sets=0
r={n:max(map(int.bit_count,free(n))) for n in range(1,5)}
for n in range(1,5):
    N=n*n
    for A in free(N):
        sets+=1
        for a in range(1,2*n+1):
            c=[count(A,x,a,n) for x in range(N)]
            assert max(c)<=r[n]
            cap+=N
            D=0
            for L in range(N-(n-1)*a+1):
                if L: D+=r[n]-c[L-1]
                assert D+n*A.bit_count()<=(N+2*n)*r[n]
                windows+=1
print(f"PASS {sets} triple-free sets, {cap} progression caps, {windows} sliding bounds. n=1..4, N=n^2, steps through 2n, all valid L.")
