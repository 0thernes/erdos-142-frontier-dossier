"""Check the wrap multiplicity and exceptional-coset claims on small intervals."""
from itertools import combinations
from math import comb, gcd
import json
from verify import check, ap, mask

def run():
    totals=dict(intervals=0, exception_checks=0, ordered_wraps=0,
                occurrences=0, distinct_sets=0, max_multiplicity=0)
    for n in range(3,21):
        for k in range(3,min(n,7)+1):
            totals['intervals']+=1
            ordinary=set(ap(n,k))
            seen={}
            unique={}
            for M in range(n,2*n):
                for d in range(1,(n-1)//(k-1)+1):
                    full=M//gcd(d,M)==k
                    check(full==(k*d==M),'full coset')
                    if full:
                        check(d not in unique,'two exceptions')
                        unique[d]=M
                    totals['exception_checks']+=1
                for a in range(n):
                    for d in range(1,M):
                        T=[(a+j*d)%M for j in range(k)]
                        if max(T)>=n or len(set(T))!=k:continue
                        s=mask(T)
                        if s in ordinary:continue
                        jumps={abs(x+z-2*y) for x,y,z in zip(T,T[1:],T[2:])}-{0}
                        check(jumps=={M},'nonzero jump determines modulus')
                        seen.setdefault(s,set()).add(M)
                        totals['ordered_wraps']+=1
            for s,occ in seen.items():
                xs=[i for i in range(n) if (s>>i)&1]
                values={abs(x+z-2*y) for y in xs for x,z in combinations(set(xs)-{y},2)}
                check(occ<=values and len(occ)<=3*comb(k,3),'multiplicity')
                totals['max_multiplicity']=max(totals['max_multiplicity'],len(occ))
                totals['occurrences']+=len(occ)
            totals['distinct_sets']+=len(seen)
    check(totals['max_multiplicity']>1,'must test repeated sets')
    return totals

if __name__=='__main__':
    print(json.dumps(run(),indent=2))
