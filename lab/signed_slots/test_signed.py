"""Independent exact checks for the signed projection argument. Python 3.10+."""
from fractions import Fraction
from itertools import product


def check(ok, witness):
    if not ok:
        raise ValueError(witness)


def rank(rows):
    a = [[Fraction(x) for x in row] for row in rows]
    height = 0
    for column in range(len(a[0])):
        pivot = next((i for i in range(height, len(a)) if a[i][column]), None)
        if pivot is None:
            continue
        a[height], a[pivot] = a[pivot], a[height]
        v = a[height]
        for i in range(height+1, len(a)):
            q = a[i][column]/v[column]
            a[i] = [x-q*y for x, y in zip(a[i], v)]
        height += 1
    return height


def decodes(H, t, s, u, w):
    # Homogeneous equations on differences of (a,b,c,d,e,f).
    rows = [(1,t,0,0,0,0), (1,0,s,0,0,0), (0,0,0,1,0,w),
            (1,u,0,-1,-u,0), (1,0,u,-1,0,-u)]
    target = (0,0,0,1,H,0)
    return (rank(rows) == rank(rows+[target])
            and rank(rows+[(0,0,0,1,0,0), (0,0,0,0,1,0)]) == 6)


def windows():
    certs = [(-4,1,2,7,6), (-3,2,-1,4,2), (-2,3,1,6,3), (-2,1,-1,5,4)]
    for h, (p,t,s,u,w) in enumerate(certs, 1):
        sites = {p,p+t,p+s,p+u,p+w}
        check(all(0 < abs(i) <= 4 and abs(i) != h for i in sites), (h, sites))
        check(decodes(h-p,t,s,u,w), (h, sites))
        check(not decodes(h-p+1,t,s,u,w), ('mutated target', h))
    # Enumerate pivot codes of this type at radius three. This is a restricted search.
    hit = 0
    for h in range(1,4):
        sites = [x for x in range(-3,4) if x and abs(x) != h]
        for p in sites:
            for d in product([x-p for x in sites if x != p], repeat=4):
                hit += int(decodes(h-p,*d))
    check(hit == 0, hit)
    print('4 decoding certificates, 4 target mutations rejected, 0/972 radius-three codes')


def offsets():
    count = 0
    for n in range(10):
        r = 2**n
        R = 5*r-1
        allowed = {h for h in range(1,R+1) if h % 5 in (1,3,4)}
        check(len(allowed) == 3*r, n)
        for k in (2*R+2, 2*R+3, 2*R+9):
            covered = {p+s*h for p in range(R+1,k-R+1)
                       for h in allowed for s in (-1,1)}
            check(covered == set(range(1,k+1)), (n,k))
            count += k
        for k in (4*R,4*R+1):
            check({p+s*R for p in range(R+1,k-R+1) for s in (-1,1)}
                  == set(range(1,k+1)), (n,k))
            count += k
        check(all(1 <= abs(j-R-1) <= R and abs(j-R-1) % 5
                  for j in range(1,2*R+2) if j % 5), n)
    print(count, 'positions checked across 10 stages and 50 lengths')


def intervals():
    tested = maximal = 0
    for k in range(10,18):
        for N in range(18):
            arcs = [sum(1 << (x+t*d) for t in range(k))
                    for d in range(1,(N-1)//(k-1)+1) for x in range(N-(k-1)*d)]
            for A in range(1 << N):
                tested += 1
                if any(A & arc == arc for arc in arcs):
                    continue
                sat = A
                for arc in arcs:
                    missing = arc & ~A
                    if missing.bit_count() == 1:
                        sat |= missing
                if sat != (1 << N)-1:
                    continue
                maximal += 1
                m = A.bit_count()
                check((N+2*m)**14 <= 3**14*m**24, (N,k,A))
                if k >= 16:
                    check(N**14 <= m**24, (N,k,A))
    print(tested, 'subsets checked,', maximal, 'maximal sets')
    # Non-unit steps occur first for k=10 at N=19.
    N, k = 19, 10
    arcs = [((1 << k)-1) << x for x in range(10)] + [sum(1 << (2*i) for i in range(k))]
    free = bytearray(all(A & arc != arc for arc in arcs) for A in range(1 << N))
    extra = [A for A in range(1 << N) if free[A] and
             all(not free[A | (1 << i)] for i in range(N) if not A >> i & 1)]
    check(extra and all((N+2*A.bit_count())**14 <= 3**14*A.bit_count()**24 for A in extra), extra)
    print('N=19, k=10,', len(extra), 'maximal sets with steps 1 and 2 tested')


if __name__ == '__main__':
    windows()
    offsets()
    intervals()
