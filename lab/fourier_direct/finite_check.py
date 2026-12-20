"""Independent finite checks for the four ingredients. Standard library only."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
import json

def check(b):
    if not b:
        raise ValueError("counterexample or inconsistent input")

def ap(row,q):
    return any((x+z-2*y)%q==0 for y in row for x,z in combinations(row-{y},2))

def external_forms(k,q):
    for j,l in combinations(range(1,k+1),2):
        for mid in (0,j,l):
            yield tuple(((-2 if h==mid else 1) if h in (0,j,l) else 0)%q for h in range(k+1))

def reduced(rows,q):
    # Toggle dependent rows in increasing order, even if absent in a chosen subset.
    def visit(j,basis,mask):
        if j==len(rows):
            if mask:yield mask,(-1)**(len(basis)+1)
            return
        v=list(rows[j])
        for i,b in basis:
            v=[(x-v[i]*y)%q for x,y in zip(v,b)]
        if not any(v):return
        i=next(i for i,x in enumerate(v) if x)
        b=[x*pow(v[i],-1,q)%q for x in v]
        yield from visit(j+1,basis,mask)
        yield from visit(j+1,basis+[(i,b)],mask|(1<<j))
    return list(visit(0,[],0))

def incidence():
    checked=survive=0
    for q in [3,5,7,11]:
        for k in range(2,5):
            forms=list(external_forms(k,q))
            terms=reduced(forms,q)
            survive+=len(terms)
            check(all(row[0]!=0 for row in forms))
            check(all(1<=s.bit_count()<=k+1 for s,_ in terms))
            matches={}
            for xs in combinations(range(q),k):
                X=frozenset(xs)
                if ap(X,q):continue
                for i in range(q):
                    vec=(i,*xs)
                    bits=sum(1<<j for j,v in enumerate(forms) if sum(a*b for a,b in zip(v,vec))%q==0)
                    if bits not in matches:
                        matches[bits]=sum(v for s,v in terms if s&bits==s)
                    check(matches[bits]==int(ap(X|{i},q)))
                    checked+=1
    return checked,survive

def centered():
    count=0
    for q in (3,5,7,11):
        V=range(q)
        rows=[frozenset(x) for k in range(4) for x in combinations(V,k) if not ap(frozenset(x),q)]
        # Nonuniform rational means, testing the identity before averaging.
        w={i:F(3+(i*3)%7,128) for i in V}
        for i in V:
            a={I:(-1)**(len(I)+sum(I))*(1+(3*sum(I)+len(I))%9) for I in rows if ap(I|{i},q)}
            raw=sum(x*y*prod(w[v] for v in I|J) for I,x in a.items() for J,y in a.items())
            orth=sum(prod(w[v]*(1-w[v]) for v in H)*
                     sum(x*prod(w[v] for v in I-H) for I,x in a.items() if H<=I)**2 for H in rows)
            check(raw==orth)
            count+=1
    return count

def parseval():
    # Integral coefficients in the cyclotomic group algebra.
    # Summation over the external variable annihilates the nonzero frequencies.
    count=0
    for q in (3,5,7):
        for d in (1,2,3):
            for coeffs in product((0,1,-2),repeat=d):
                if not any(coeffs):continue
                fibres=[[] for _ in range(q)]
                for eta in product(range(q),repeat=d):
                    v=sum(x*y for x,y in zip(coeffs,eta))%q
                    fibres[v].append(3-((sum(eta)**2+eta[0])%11))
                check(all(len(f)==q**(d-1) for f in fibres))
                powers=[sum(f) for f in fibres]
                lhs=0
                for u,x in enumerate(powers):
                    for v,y in enumerate(powers):
                        hist=[0]*q
                        for i in range(q):hist[(u-v)*i%q]+=x*y
                        check(len(set(hist[1:]))==1)
                        lhs+=hist[0]-hist[-1]
                check(F(lhs,q**(2*d))==F(sum(x*x for x in powers),q**(2*d-1)))
                check(F(lhs,q**(2*d))<=F(sum(x*x for f in fibres for x in f),q**d))
                count+=1
    return count

def run():
    for R in range(1,129):
        c=sum(1 for s in range(R+1) for m in range(1,R+1-s) for l in range(1,R+1-s))
        check(6*c==R*(R+1)*(2*R+1) and 3*c<=(R+1)**3)
    x=F(1)
    r=k=F(1,65536)
    margin=F(5,6)*(F(31,32)*(F(93,256)*x-32*r)-31*k)-F(7,6)*(x/4+r)
    check(margin>0)
    cases,survivors=incidence()
    return dict(panel_orders=128,extreme_slack=str(margin),rejection_checks=cases,
                independent_terms=survivors,centered_checks=centered(),parseval_checks=parseval())

if __name__=="__main__":
    print(json.dumps(run(),sort_keys=True,indent=2))
