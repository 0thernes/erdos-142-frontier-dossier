"""Exact tests for the seven-pair decoder and the nine-term theorem."""
from fractions import Fraction
from itertools import chain
from math import gcd
from functools import reduce

LINKS = [(-5, -5), (1, -4), (-5, 1), (-5, -4), (-4, -5), (-5, -5)]
STORES = [(0, 1, -4), (0, 2, -4), (1, 1, 0), (2, 1, -4),
          (3, 1, 0), (4, 2, 1), (5, 1, 0), (6, 1, -4)]
SITES = {-5, -4, 0, 1}

def check(ok, info):
    if not ok:
        raise ValueError(info)

def form(i, col, u):
    row = [0]*21
    row[3*i] = 1
    row[3*i+col] = u
    return row

def dot(r, x):
    return sum(a*b for a,b in zip(r,x))

def matrix(links=LINKS, stores=STORES):
    out = []
    for i, pair in enumerate(links):
        for j, u in enumerate(pair, 1):
            out.append([a-b for a,b in zip(form(i,j,u), form(i+1,j,u))])
    return out+[form(*t) for t in stores]

def rank(M):
    A = [[Fraction(x) for x in row] for row in M]
    h = 0
    for j in range(21):
        i = next((i for i in range(h, len(A)) if A[i][j]), None)
        if i is None:
            continue
        A[i], A[h] = A[h], A[i]
        row = [x/A[h][j] for x in A[h]]
        for i in range(h+1, len(A)):
            if A[i][j]:
                A[i] = [x-y*A[i][j] for x,y in zip(A[i],row)]
        h += 1
    return h

def test_decoder():
    check(all(x in SITES for x in chain(*LINKS)), 'invalid link')
    check(all(u in SITES for _,_,u in STORES), 'invalid code')
    M = matrix()
    Y, P = form(6,2,-1), form(6,2,0)
    vector = [500,125,125, 0,25,25, 20,5,30, 0,1,50, -40,-7,40, 0,3,48, 60,15,60]
    check(reduce(gcd,vector)==1, 'not primitive')
    check(all(dot(r,vector)==0 for r in M+[Y]), 'wrong kernel')
    check(dot(P,vector)==60, 'wrong pivot')
    check((rank(M),rank(M+[Y]),rank(M+[P]))==(20,20,21), 'rank')
    check(rank(M+[form(6,2,-3)])==21, 'wrong output did not fail')
    rejected = 0
    for i,(r,j,u) in enumerate(STORES):
        for t in SITES-{u}:
            m = matrix(stores=STORES[:i]+[(r,j,t)]+STORES[i+1:])
            rejected += rank(m+[Y])!=20 or rank(m+[P])!=21
    check(rejected==24, ('mutations',rejected))
    print('ranks 20,20,21; all 24 single-site mutations and the wrong target rejected')

def check_interval(n):
    ap = []
    for d in range(1,(n-1)//8+1):
        for a in range(n-8*d):
            ap.append((sum(1<<(a+i*d) for i in range(9)),1<<(a+4*d)))
    full = (1<<n)-1
    count = central = only = 0
    for mask in range(full+1):
        holes = mask ^ full
        mid = other = 0
        for row,center in ap:
            missing = row & holes
            if not missing:
                break
            if missing & (missing-1) == 0:
                if missing == center:
                    mid |= missing
                else:
                    other |= missing
        else:
            if mid | other != holes:
                continue
            count += 1
            central += bool(mid)
            only += bool(mid & ~other)
            m = mask.bit_count()
            check((n+4*m)**27 <= 5**27*m**47,(n,mask))
            check((m+mid.bit_count())**27 <= m**47,('center',n,mask))
    return count,central,only

if __name__=='__main__':
    test_decoder()
    data = [check_interval(n) for n in range(20)]
    check(data[9]==(9,1,1) and data[17]==(47,38,0) and data[19]==(91,80,13), data)
    print('N 0..19, (saturated sets, sets with a centre witness, sets needing a centre witness)')
    print(data)
    print('totals',tuple(map(sum,zip(*data))))
