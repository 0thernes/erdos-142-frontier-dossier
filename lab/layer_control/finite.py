"""Exact small controls for LayerControl. Existence in the limit is a paper argument."""
from itertools import combinations, product
from pathlib import Path
from collections import Counter
import json

def rows(k, p, b, radius):
    delta = b - 10*p
    for x in range(p):
        for h in range(-radius,radius+1):
            v=tuple(x+i*h+(delta if i==k-1 else 0) for i in range(k))
            if min(v)>=0 and max(v)<p:
                yield v

def control():
    counts=Counter()
    for k in range(3,9):
        for p in [31,67,101]:
            index=list(range(k-1))+[k]
            for delta in range(0,p//10+1):
                b=10*p+delta
                R=list(rows(k,p,b,p//(3*k)))
                degrees=Counter((i,x) for v in R for i,x in enumerate(v))
                assert min(degrees[0,x] for x in range(p))*20*k>=p
                assert max(degrees.values())<=p
                for i,j in combinations(range(k),2):
                    assert len({(v[i],v[j]) for v in R})==len(R)
                for v in R:
                    sites=[z+10*p*j for z,j in zip(v,index)]
                    slope=sites[1]-sites[0]
                    assert all(z==v[0]+i*slope+(i==k-1)*b for i,z in enumerate(sites))
                counts['widths']+=1
                counts['candidate_rows']+=len(R)
    # Small prime. Use a wider range of slopes to exercise degree dependence.
    p,k,S=7,3,{0,1,3}
    images=[frozenset((u*x+v)%p for x in S) for u in range(1,p) for v in range(p)]
    assert all(all((x+2*d)%p not in A for x in A for d in range(1,p) if (x+d)%p in A) for A in images)
    for y,z in combinations(range(p),2):
        assert sum(y in A and z in A for A in images)==len(S)*(len(S)-1)
    for delta in [0,1]:
        R=list(rows(k,p,10*p+delta,2))
        for i in range(k):
            j,l=[h for h in range(k) if h!=i]
            for y in range(p):
                Q=[v for v in R if v[i]==y]
                vals=[sum(v[j] in A and v[l] in B for v in Q) for A,B in product(images,repeat=2)]
                N=len(vals)
                assert sum(vals)*p**2==N*len(Q)*len(S)**2
                assert N*sum(z*z for z in vals)-sum(vals)**2<=N*sum(vals)
                counts['pointwise_variances']+=1
                counts['affine_pair_trials']+=N
        unique=sorted(set(images),key=sorted)
        for A in product(unique,repeat=k):
            sites={10*p*t+x for t,T in zip([0,1,3],A) for x in T}
            assert not any(2*y-x in sites for x in sites for y in sites if x<y)
            F=[v for v in R if all(z in A[i] for i,z in enumerate(v))]
            U=set()
            for v in F:
                labels=set(enumerate(v))
                if not labels.intersection(U):
                    U.update(labels)
            assert all(U.intersection(enumerate(v)) for v in F)
            assert len(F)<=sum(sum(v[i]==y for v in F) for i,y in U)
            counts['layered_sets']+=1
    bad={10*p*t+x for t in range(3) for x in S}
    assert any(x+10*p in bad and x+20*p in bad for x in bad)
    assert any((x+2*d)%p in {0,1,2} for x in [0,1,2] for d in range(1,p) if (x+d)%p in {0,1,2})
    print("Rejected consecutive layer indices and a nonfree modular seed.")
    # Equations in the paper, including the shifted last layer, both phases and both endpoint widths.
    for k,p in product(range(3,9),(2003,5003)):
        w=6*p
        n=4*k*w
        for t in (0,2*(k+1)):
            for delta in range(1+w//(1000*k)):
                b=w+delta
                counts["lift_width_phases"]+=1
                for x in range((p+3)//4,p//3+1):
                    xi=x-t*delta
                    lo=-(-(40*k*xi+p)//(40*k*(k-1)))
                    hi=(40*k*xi-p)//(40*k*(k-2))
                    assert (hi-lo+1)*20*k*k>=p
                    for q in {lo,hi,(lo+hi)//2}:
                        Z=[(2*(t+i)+1)*b+xi-i*q for i in range(k)]
                        V=[z-b*((z+b)//(2*b)) for z in Z]
                        assert 0<=Z[0]<Z[-1]<2*n and all(z==Z[0]+i*(2*b-q) for i,z in enumerate(Z))
                        assert 0<=V[0]<V[-1]<n and 2*(b-q)>=w
                        for i,v in enumerate(V):
                            E=int(i==k-1)
                            local=x+i*(delta-q)+E*(delta+p//2)
                            assert 0<=local<p
                            assert v==(t+i+E)*w-E*(p//2)+local
                            assert v==V[0]+i*(b-q)+E*b
                        counts["lifted_rows"]+=1
    return dict(counts)

if __name__=='__main__':
    if not __debug__:raise SystemExit("Assertions must be enabled")
    data=control()
    raw=(json.dumps(data,sort_keys=True,indent=2)+'\n').encode()
    out=Path(__file__).with_name('controls.json')
    if out.exists():assert raw==out.read_bytes()
    else:out.write_bytes(raw)
    print(data)
    print("PASS")
