"""Integer-only exhaustive checks for the near-modulus obstruction."""
from math import gcd
from functools import lru_cache
import json
from verify import ap, allinfo, check, mask, contained

@lru_cache(None)
def units(m):
    return [a for a in range(1,m) if gcd(a,m)==1]

def grid(m,k):
    return set(mask((a+b*i)%m for i in range(k)) for a in range(m)
               for b in range(1,m) if m//gcd(b,m)>=k)

def slopes():
    cases=images=rejected=sharp=0
    for M in range(3,39):
        for k in range(3,min(M,10)+1):
            A=set(ap(M,k))
            for d in range(1,(M-1)//(k-1)+1):
                L=M//gcd(d,M)
                total=M*len(units(M))
                good=sum(mask((x+b*d*i)%M for i in range(k)) in A for b in units(M)
                         for x in range(M))
                if L==k:
                    check(good==total,'coset')
                    rejected+=1
                else:
                    if L==k+1:
                        check(good*L==2*total,'one missing point')
                    else:
                        expected=sum(max(0,L-(k-1)*min(u,L-u)) for u in units(L))
                        check(good*L*len(units(L))==total*expected,'ordering rigidity')
                    check(3*good<=2*total,'one-third loss')
                    sharp+=int(3*good==2*total)
                images+=total
                cases+=1
    return dict(step_cases=cases,ordered_images=images,full_cosets=rejected,
                sharp_cases=sharp)

def tau(edges):
    @lru_cache(None)
    def solve(E):
        if not E:return 0
        first=next(iter(E))
        return 1+min(solve(frozenset(e for e in E if not e&(1<<i)))
                     for i in range(first.bit_length()) if first>>i&1)
    return solve(frozenset(edges))

def compare(n,k):
    M=n+(n%k==0)
    R,H=allinfo(n,k)
    A=set(ap(n,k))
    W=grid(M,k)-set(ap(M,k))
    ds=range(1,5)
    optimal={d:0 for d in ds}
    tests=nontrivial=0
    records=[]
    for u in range(1<<n):
        edges=[e for e in A if contained(u,e)]
        D=max(sum(bool(e>>i&1) for e in edges) for i in range(n))
        if D>max(ds):continue
        records.append((u,D,len(edges)))
        for d in ds:
            if D<=d:optimal[d]=max(optimal[d],H[u])
    for u,D,e in records:
        active=[d for d in ds if D<=d and optimal[d]==H[u]]
        if not active:continue
        t=tau(frozenset(f for f in W if contained(u,f)))
        for d in active:
            q=1<<(k*d)
            left=3*M*t+3*(M-n)*u.bit_count()
            check((1<<left)*pow(q-1,M*e)>=pow(q,M*e),'entropy bound')
            tests+=1
            nontrivial+=int(e>0)
    return dict(n=n,k=k,M=M,tests=tests,positive_edges=nontrivial,cap_counts=optimal)

if __name__=='__main__':
    cases=[compare(n,k) for k in range(3,7) for n in range(k,14)]
    check(len(grid(3,3)-set(ap(3,3)))==0,'coset control')
    check(allinfo(3,3)[1][-1]==7,'full interval optimum')
    report=dict(slopes=slopes(),tests=sum(c['tests'] for c in cases),
                positive_edges=sum(c['positive_edges'] for c in cases),
                false_control='k=M=n=3, U full, no wrap edge and one ordinary edge',
                intervals=cases)
    print(json.dumps(report,indent=2))
