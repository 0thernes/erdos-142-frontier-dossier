"""Finite controls for the binary translates and actual two-phase lift."""
from pathlib import Path
from itertools import product
from functools import cache
from collections import Counter
import json

def free(A):
    return all(2*y-x not in A for x in A for y in A if x<y)

def mask(v):
    return sum(1<<x for x in set(v))

def pre(x,c,w):
    a=x+c
    z=a+w*(a//w)
    for u in (z,z+w):
        assert u-w*((u+w)//(2*w))==a
    return z,z+w

def real(v,c,w):
    return any(x!=z and x+z==2*y for x,y,z in product(*(pre(x,c,w) for x in v)))

def controls():
    K=Counter()
    edges={}
    for w in range(1,21):
        E=set()
        for x,y in product(range(30),repeat=2):
            for sign in (-1,1):
                z=2*y+sign*w-x
                if not 0<=z<30:continue
                v=x,y,z
                E.add(mask(v))
                opts=[real(v,c,w) for c in (0,w//2)]
                assert any(opts)
                K["triples"]+=1
                K["requires_other_phase"]+=int(not opts[0])
                K["repeated_labels"]+=int(len(set(v))<3)
        edges[w]=E
    assert not real((0,1,4),0,2) and real((0,1,4),1,2)
    R=[0]*21
    def visit(n,A):
        R[n]=max(R[n],len(A))
        if n<20:
            visit(n+1,A)
            if all(2*y-n not in A for y in A):
                visit(n+1,A|{n})
    visit(0,set())
    for b in range(1,11):
        E=sorted(e for e in edges[b]|edges[2*b] if e<1<<10)
        @cache
        def nu(m):
            return max([0]+[1+nu(m^e) for e in E if m&e==e])
        @cache
        def tau(m):
            for e in E:
                if m&e==e:
                    return 1+min(tau(m^(1<<i)) for i in range(10) if e>>i&1)
            return 0
        for n in range(1,11):
            for m in range(1<<n):
                A={i for i in range(n) if m>>i&1}
                if not free(A):continue
                T=tau(m)
                assert T<=3*nu(m)
                assert 2*(len(A)-T)<=R[n+b]<=R[n]+R[b]
                V=A|{x+b for x in A}
                if T==0:
                    assert len(V)==2*len(A) and free(V)
                    K["clean_unions"]+=1
                K["cover_checks"]+=1
                if len(A)==R[n]:K["maxima"]+=1
                if n>=2*b:
                    A0={x for x in A if x<n-2*b}
                    off=[]
                    for w in (b,2*b):
                        for c in (0,w//2):
                            lifted={z:x for x in A0 for z in pre(x,c,w)}
                            assert not lifted or max(lifted)<2*n
                            off.append({mask((lifted[x],lifted[y],lifted[2*y-x]))
                                for x in lifted for y in lifted if x<y and 2*y-x in lifted})
                    assert set.union(*off)=={e for e in E if mask(A0)&e==e}
                    K["four_phase_checks"]+=1
    # Neither one of the two widths alone suffices for the short union.
    A={0,2}
    assert free(A) and not any(mask(A)&e==e for e in edges[1]) and not free(A|{x+1 for x in A})
    A={0,1}
    assert free(A) and not any(mask(A)&e==e for e in edges[4]) and not free(A|{x+2 for x in A})
    assert K['requires_other_phase']>0
    return dict(K)
if __name__=="__main__":
    if not __debug__:raise RuntimeError("Assertions required")
    data=controls()
    print(data)
    raw=(json.dumps(data,indent=2,sort_keys=True)+'\n').encode()
    path=Path(__file__).with_name("checks.json")
    if path.exists():assert raw==path.read_bytes()
    else:path.write_bytes(raw)
    print('PASS')
