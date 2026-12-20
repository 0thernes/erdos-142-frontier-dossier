"""Exact interval and wrap audit. Uses only the Python standard library."""
from itertools import combinations
from collections import Counter
from functools import lru_cache
from math import prod
from pathlib import Path
import json

def check(ok,kind):
    if not ok:raise AssertionError(kind)

def mask(points):
    return sum(1<<x for x in set(points))

def contained(u,v):
    return (u&v)==v

@lru_cache(None)
def ap(n,k):
    return tuple(mask(range(x,x+k*d,d)) for d in range(1,n) for x in range(n-(k-1)*d))

@lru_cache(None)
def allinfo(n,k):
    V=1<<n
    valid=[int(not any(contained(u,e) for e in ap(n,k))) for u in range(V)]
    r=max(u.bit_count() for u in range(V) if valid[u])
    for i in range(n):
        b=1<<i
        for u in range(V):
            if u&b:valid[u]+=valid[u^b]
    return r,valid

@lru_cache(None)
def ambient(p,k):
    return Counter(mask((a+d*j)%p for j in range(k)) for a in range(p) for d in range(1,p))

def verify(p,k):
    # p is prime. Count ordered affine patterns, preserving their multiplicities.
    check(p>=k>=3 and all(p%j for j in range(2,p)),'domain')
    F=ambient(p,k)
    check(sum(F.values())==p*(p-1),'ordered count')
    tests=equal=0
    witness=None
    r,H=allinfo(p,k)
    rect=[(m,p*(p-1)*allinfo(m,k)[0],len(ap(m,k))) for m in range(k,p+1)]
    for u in range(1<<p):
        size=u.bit_count()
        T=sum(c for e,c in F.items() if contained(u,e))
        A=sum(1 for e in ap(p,k) if contained(u,e))
        check(T>=2*A,'reverse direction')
        if witness is None and A==0 and T>0:witness=(u,A,T)
        for m,F0,P in rect:
            lhs=m*(p-1)*size
            rhs=F0+P*T
            check(lhs<=rhs,'projection')
            tests+=1
            equal+=int(lhs==rhs)
    check(witness is not None,'wrapped example')
    # Independent direct check of the double count, including all directions at k=p.
    ds=0
    for u in (0,witness[0],(1<<p)-1,mask(range(0,p,2))):
        T=sum(c for e,c in F.items() if contained(u,e))
        for m,F0,P in rect:
            hits=bad=0
            for a in range(p):
                for d in range(1,p):
                    z=mask(i for i in range(m) if u>>(a+i*d)%p&1)
                    B=sum(1 for e in ap(m,k) if contained(z,e))
                    check(z.bit_count()<=allinfo(m,k)[0]+B,'deletion')
                    hits+=z.bit_count()
                    bad+=B
                    ds+=1
            check(hits==m*(p-1)*u.bit_count(),'first moment')
            check(bad==P*T,'second moment')
    return dict(p=p,k=k,tests=tests,equalities=equal,direct_grids=ds,wrap=witness,
                interval_max=r,interval_count=H[-1])

def falsify():
    # Replacing T by twice the ordinary edge count or by unordered modular sets.
    for p in (5,7,11,13):
        for k in range(3,p+1):
            for m in range(k,p+1):
                F0=p*(p-1)*allinfo(m,k)[0]
                P=len(ap(m,k))
                for u in range(1<<p):
                    lhs=m*(p-1)*u.bit_count()
                    if lhs<=F0:continue
                    T=sum(c for e,c in ambient(p,k).items() if contained(u,e))
                    W=2*sum(1 for e in ap(p,k) if contained(u,e))
                    if lhs>F0+P*W:
                        return dict(p=p,k=k,m=m,host=[i for i in range(p) if u>>i&1],
                          twice_ordinary=W,directed=T,lhs=lhs,wrong=F0+P*W,correct=F0+P*T)
    raise AssertionError('invalid ordinary replacement did not fail')

def main():
    trials=[verify(p,k) for p in (5,7,11,13) for k in range(3,min(6,p-1)+1)]
    bad=falsify()
    result={'tests':sum(x['tests'] for x in trials),'direct_grids':sum(x['direct_grids'] for x in trials),
            'fail_ordinary':bad,'cases':trials}
    print(json.dumps(result,indent=2))

if __name__=='__main__':main()
