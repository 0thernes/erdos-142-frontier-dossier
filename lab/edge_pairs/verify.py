# SPDX-License-Identifier: Apache-2.0
"""Exhaustive checks. No external packages. Run with Python 3.10 or later."""
from itertools import combinations
from collections import Counter
from math import comb
from fractions import Fraction as F

def require(value, *args):
    if not value:
        raise ValueError(args)

def free_sets(n,k):
    edges = [sum(1 << (a+i*d) for i in range(k))
             for d in range(1,(n-1)//(k-1)+1) for a in range(n-(k-1)*d)]
    return edges,[s for s in range(1<<n) if all(s&e!=e for e in edges)]

def count_completions(n,B):
    hits=Counter()
    for x,y in combinations(B,2):
        for z in (2*x-y,2*y-x):
            if 0<=z<n:
                hits[z]+=1
        if (x+y)%2==0:
            hits[(x+y)//2]+=1
    return hits

def charge(B,k):
    # Match the Lean domain and the two truncations. Out-of-range
    # rounded midpoints may add unnecessary removals in this version.
    lost=Counter()
    for x,y in combinations(B,2):
        for z in (2*x-y,2*y-x,(x+y)//2):
            for i in range(k):
                lost[max(0,z-i)] |= 1<<x
    for x in B:
        for j in range(3*k-1):
            lost[max(0,x+k-1-j)] |= 1<<x
    return lost

def check(n,k):
    edges,free=free_sets(n,k)
    b=max(map(int.bit_count,free))
    r=n-k+1
    mx=tests=0
    for s in free:
        B=[x for x in range(n) if s>>x&1]
        v=len(B)
        lost=charge(B,k)
        cost=3*k*comb(v,2)+(3*k-1)*v
        require(sum(mask.bit_count() for mask in lost.values())<=cost,n,k,s)
        for a in range(r):
            block=((1<<k)-1)<<a
            keep=s&~lost[a]
            require(not (block&keep),n,k,s,a)
            allowed=block|keep
            require([p for p in edges if allowed&p==p]==[block],n,k,s,a)
            tests+=1
        if v!=b: continue
        mx+=1
        hits=count_completions(n,B)
        far=sum(3*(y-x)>n-1 for x,y in combinations(B,2))
        C=comb((b+1)//2,2)
        require(far>=C,n,k,B,far,C)
        A=sum(hits.values())
        require(A<=3*comb(b,2)-C,n,k,B)
        if k!=3: continue
        q=min(sum(x%2==i for x in B) for i in (0,1))
        p=b-q
        minority=0 if sum(x%2==0 for x in B)==q else 1
        W=sum(count for x,count in hits.items() if x%2==minority)
        require(A<=3*comb(b,2)-C-p*q,n,B)
        require(4*W<=4*q*(b-1)+p*p+2*q*(q-1),n,B)
        # A triple starting in the minority parity has two minority sites.
        charges=[sum(hits[x] for x in range(a,a+3)) for a in range(r)]
        require(sum(charges)<=3*A,n,B)
        require(sum(charges[minority::2])<=A+W,n,B)
    return len(free),tests,mx

def main():
    total=[0]*3
    for k,stop in [(3,16),(4,13),(5,11),(6,10)]:
        rows=[check(n,k) for n in range(k,stop+1)]
        sums=list(map(sum,zip(*rows)))
        print(f'k={k} N={k}..{stop} hosts={sums[0]} starts={sums[1]} maximizers={sums[2]}')
        total=[x+y for x,y in zip(total,sums)]
    # Tests of the explicit constants at all endpoints of the proof ranges.
    for q in [F(0),F(2,5)]:
        require(F(13,4)-q+F(7,2)*q*q<=F(341,100))
    require(F(33,8)-3*F(2,5)*F(3,5)<F(341,100))
    # Deleting only the buffer fails on the AP {0,6,12}.
    require(0 in range(3) and 6>=2*3 and 12>=2*3)
    require(0 in count_completions(13,[6,12]))
    require(charge([6,12],3)[0] & (1<<6))
    print('PASS hosts, starts, maximizers',*total)

if __name__=='__main__':
    main()
