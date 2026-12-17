"""Finite stress tests for the placements in Adaptive.tex. Python 3.10+."""
from fractions import Fraction as F
from itertools import combinations

def require(q,msg):
    if not q:
        raise ValueError(msg)

def free(s):
    return all(2*y-x not in s for x,y in combinations(sorted(s),2))

def sample(m):
    # A small admissible set, independent of the optimal-set construction.
    u=set()
    for v in range(m):
        if v%7!=2 and not any(2*y-v in u for y in u):
            u.add(v)
    return u

def check():
    tests=0
    for m in range(1,17):
        T=sample(18*m)
        rev={18*m-1-v for v in T}
        past=sample(m)
        for t in range(m+1):
            total=0
            for q in range(17):
                a=t+q*m
                if q<9:
                    src=T
                    x=a
                else:
                    src=rev
                    x=18*m-a-m
                require(0<=x<=10*m,"window outside source")
                first={i-x for i in src if x<=i<x+m}
                original={i for i in T if a<=i<a+m}
                pulled={x+i if q<9 else 18*m-1-(x+i) for i in first}
                require(pulled==original,"reflection")
                total+=len(first)
                later={i-x for i in src if x+4*m<=i<x+8*m}
                union=past|{2*m+y for y in first|later}
                require(free(union),"crossing progression")
                tests+=1
            require(total==sum(t<=v<t+17*m for v in T),"partition")
        if m>=2:
            require(not free({3*m-1,6*m,9*m+1}),"uncoupled example")
    require(F(72,10)+F(1001,1000)<17*F(499,1000),"intercept")
    require(F(42,10)<17*F(249,1000),"slope")
    require(34*100*2000 < 10**12,"offsets")
    require(2**17>10**5 and 510000==17*3*10000,"chain")
    require(10001**10000>2*10000**10000,"growth")
    require(60*40*1000==2400000,"final normalization")
    require(F(3)+F(12,10)==F(42,10),"potential")
    print("PASS",tests,"candidate offsets and orientations, with reflection and uncoupled controls")
    print("PASS integer and rational comparisons in the adaptive proof")
if __name__=="__main__":
    check()
