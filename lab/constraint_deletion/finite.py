"""Independent exact checks. Only the Python standard library is used."""
from fractions import Fraction as Q
from collections import Counter
from itertools import combinations, product
from math import prod
from pathlib import Path

def interval(n,k):
    edges=[sum(1 << (a+i*d) for i in range(k)) for d in range(1,n)
           for a in range(n-(k-1)*d)]
    alt=[sum(1<<x for x in tpl) for tpl in combinations(range(n),k)
         if len({b-a for a,b in zip(tpl,tpl[1:])})==1]
    assert len(edges)==len(alt) and set(edges)==set(alt)
    return edges

def stats(n,k):
    edges=interval(n,k)
    violations=[sum(1<<i for i,e in enumerate(edges) if s&e==e) for s in range(1<<n)]
    N=Counter((s.bit_count(),mask.bit_count()) for s,mask in enumerate(violations))
    best=[0]*(1<<n)
    layers=0
    for s,mask in enumerate(violations):
        if not mask:
            best[s]=s
        else:
            best[s]=max((best[s^(1<<i)] for i in range(n) if (s>>i)&1),key=int.bit_count)
        rem=s
        score=0
        while rem:
            first=best[rem]
            assert first and not violations[first]
            after=rem^first
            assert violations[rem].bit_count()>=after.bit_count()+violations[after].bit_count()
            score+=after.bit_count()
            rem=after
            layers+=1
        assert score<=mask.bit_count()
    return N,violations,best[-1].bit_count(),len(edges),layers

def hard(N,z):
    return sum(a*z**i for (i,e),a in N.items() if not e)
def soft(N,z,q):
    return sum(a*z**i*q**e for (i,e),a in N.items())
def checks():
    points=[(Q(0),Q(1)),(Q(1),Q(0)),(Q(2),Q(1,16)),(Q(1,3),Q(2,5)),
            (Q(2),Q(1,2)),(Q(3),Q(1,3)),(Q(5),Q(1,5)),(Q(5),Q(1))]
    tables={}
    counts=Counter()
    rows=['k\tn\tr\tedges\tindependent\tstates\tlayers']
    for k,n in product(range(3,7),range(17)):
        N,masks,r,num,L=stats(n,k)
        tables[n,k]=(N,r)
        assert max(i for i,e in N if not e)==r
        counts['states']+=1<<n
        counts['layers']+=L
        rows.append(f'{k}\t{n}\t{r}\t{num}\t{hard(N,1)}\t{1<<n}\t{L}')
        for z,q in points:
            P=soft(N,z,q)
            assert hard(N,z)<=P<=prod(hard(N,z*q**j) for j in range(n))
            counts['bounds']+=1
            if n%2==0:
                Nh,rh=tables[n//2,k]
                assert P<=soft(Nh,z,q)**2
                if z*q==1 and z>=1:
                    # Equal internal and crossing penalty.
                    assert r<=2*rh and P>=z**r
                    assert z**(2*rh-r)*P>=z**(2*rh)
                counts['splits']+=1
        if num<=15:
            rank=[0]*(1<<num)
            for s,mask in enumerate(masks):
                rank[mask]=max(rank[mask],s.bit_count())
            for bit in range(num):
                b=1<<bit
                for t in range(1<<num):
                    if t&b: rank[t]=max(rank[t],rank[t^b])
            assert rank[0]==r and rank[-1]==n
            for u in (2,3,7):
                # With probability 1/u each constraint is independently absent.
                v=sum(u**m*(u-1)**(num-j.bit_count()) for j,m in enumerate(rank))
                assert v<=soft(N,Q(u),Q(1,u))*u**num
                counts['annealed']+=1
            counts['deletion_masks']+=len(rank)
    N,_=tables[3,3]
    z,q=Q(2),Q(1,16)
    assert soft(N,z,q)>prod(hard(N,z*q**(2*j)) for j in range(3))
    print('Faster geometric decay rejected on one triple.')
    print(dict(counts))
    return '\n'.join(rows)+'\n'

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    data=checks()
    path=Path(__file__).with_name('finite.tsv')
    if path.exists():assert data==path.read_text(encoding='utf8')
    else:path.write_bytes(data.encode())
    print('PASS')
