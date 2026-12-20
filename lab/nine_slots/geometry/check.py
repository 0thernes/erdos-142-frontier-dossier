"""Exact finite tests of the geometry. The product argument is given in the paper."""
from itertools import product
from collections import defaultdict
def require(ok):
    if not ok:
        raise ValueError("geometry check failed")

I=(-3,-2,-1,0,2,3,4,5)
tags={i*j%1009 for i in I for j in (1,31)}
require(len(tags)==15 and tags.isdisjoint({1,31}))
require(all(x==y or any((x+j*(y-x))%1009 not in tags for j in range(9))
            for x,y in product(tags,repeat=2)))
for i in (1,2,3):
    got={(x,y) for x,y in product(tags,repeat=2) if (x-y-32*i)%1009==0}
    expected=set() if i==1 else {(i,(-31*i)%1009),(31*i,(-i)%1009)}
    require(got==expected)
rows=[(10*y-2*x,x+5*y) for x,y in product(range(5),repeat=2)]
require(all(len({a+j*b for a,b in rows})==25 for j in (-1,0,1)))
classes=defaultdict(list)
for t in product(rows,repeat=2):
    classes[tuple(sum((a+j*b)**2 for a,b in t) for j in range(-5,6))].append(t)
for group in classes.values():
    A=set()
    X=set()
    d=4*(2018*20000+32)
    for (a,b),(c,e) in group:
        P,Q=a+1001*c,b+1001*e
        p=4*1009*(P+1000000)
        for step in (4*(1009*(Q+20000)+1),4*(1009*(20000-Q)+31)):
            X.add(p+step)
            A.update(p+i*step for i in I)
    require(min(A)>=0 and len(X)==2*len(group) and X.isdisjoint(A))
    require(all(x-d in A for x in X))
    require(all(x>=y or any(x+j*(y-x) not in A for j in range(2,9))
                for x,y in product(A,repeat=2)))
    T=[(i,u,z) for i in (1,2,3) for u,z in product(A,repeat=2) if (u-z)//i==d]
    require(0<len(T)<=2*len(A) and all(i!=1 and u-z==i*d for i,u,z in T))
    require(4*len(group)*len(T)<=3*len(A)**2*len(X))
print('Verified 225 tag pairs, three token offsets and', len(classes),'moment classes for all 625 two-row products.')
