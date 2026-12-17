"""Exact finite regression tests for the geometry and the transfer inequality."""
from fractions import Fraction as Q
from itertools import product

def cut(a,b,h,x):
    i=next(j for j,start in enumerate(a) if start>=x)
    n=min(a[i],4*x)
    intervals=[(0,b[i-h]),*((a[j],b[j+1]) for j in range(i-h,i))]
    width=sum(end-start for start,end in intervals)
    return n,intervals,width

def check(a,b,h,x):
    n,cover,w=cut(a,b,h,x)
    if not (x<=n<=4*x and len(cover)<=h+1 and 4*2**h*w<=(2**h+4)*n):
        raise ValueError((a,b,h,x,n,cover,w))
    # Check every portion of support below n by interval containment.
    for u,v in [(0,1),*zip(a,b[1:])]:
        if u<n and not any(lo<=u and min(v,n)<=hi for lo,hi in cover):
            raise ValueError(('uncovered',a,b,h,x,u,v))

def main():
    cases=0
    # Each step chooses an extra gap and either a narrow, middle or full block.
    for plan in product(product((0,1,19),(0,1,2)),repeat=4):
        a,b=[],[1]
        for extra,mode in plan:
            start=2*b[-1]+extra
            a.append(start)
            b.append(start+1+(start-b[-1]-1)*mode//2)
        for h in range(len(a)):
            x0=2*b[h]
            for x in {x0,a[-1],*(v+d for v in a for d in (-1,0,1))}:
                if x0<=x<=a[-1]:
                    check(a,b,h,x)
                    cases+=1
    for i in range(1,1001):
        eta=Q(i,4000)
        if (Q(1,4)+2*eta)*(1+eta) > (1-eta)*(Q(1,4)+6*eta):
            raise ValueError(eta)
    # Deleting the end constraint permits near-full blocks before every cut.
    b=[1,100,10000,1000000,100000000]
    a=[2*z for z in b]
    try:
        check(a,b,4,2*b[4])
    except ValueError:
        pass
    else:
        raise ValueError('invalid endpoint control passed')
    print(f'PASS {cases} valid cuts, 1000 rational tests, 1 rejected invalid schedule')

if __name__=='__main__':
    main()
