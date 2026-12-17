"""Nine-term study. Counterexample to the auxiliary two-output inequality.
All comparisons are exact. The path construction is proved in Barrier.tex.
"""
from math import factorial as fact, prod, comb
from itertools import product

M = ((1,3,18,35,25),(3,28,85,93,35),(18,85,143,85,18),
     (35,93,85,28,3),(25,35,18,3,1))
def require(ok, why):
    if not ok:
        raise ValueError(why)

def multinomial(ns):
    q,r=divmod(fact(sum(ns)),prod(map(fact,ns)))
    require(r==0,'inexact division')
    z=1
    left=sum(ns)
    for k in ns:
        z*=comb(left,k)
        left-=k
    require(z==q,'factorial versus binomial')
    return q

def certificate():
    m=[[3*x for x in row] for row in M]
    r=list(map(sum,m))
    h=[sum(m[i][j] for i,j in product(range(5),repeat=2) if i+j==s) for s in range(9)]
    require(r==list(map(sum,zip(*m)))==[246,732,1047,732,246],'marginal')
    require(h==[3,18,192,720,1137,720,192,18,3],'pair sums')
    require(sum(r)==sum(h)==3003,'block length')
    A=multinomial(r)
    B=multinomial(h)
    K=prod(map(multinomial,m))
    require(A*K==multinomial(sum(m,[])),'ordered pair count')
    require([A.bit_length(),B.bit_length(),K.bit_length()]==[6327,6377,5631],'bit lengths')
    require(2**5629<K and 2**5630<K<2**5631 and A<2**6327 and B<2**6377,'certificate')
    require(8*5630-7*6377==401 and 4*5630+7*(6377+2)==67173,'exponents')
    print('n=3003. Verified A < 2^6327, B < 2^6377, K > 2^5630')
    print('w^4 / t^7 > 2^(401L-67173). For L=168 the lower bound is 2^195.')
    require(401*168-67173==195,'threshold')

def digits(ds):
    return sum(d*25**i for i,d in enumerate(ds))
def tiny():
    count=0
    for L in (1,2,3):
        v=[digits(a) for a in product(range(5),repeat=L)]
        left,right=set(),set()
        for x,y in product(v,repeat=2):
            a,b=10*y-2*x,x+5*y
            require((a-3*b,a-2*b,a+2*b,a+3*b)==(-5*(x+y),-4*x,20*y,x+25*y),'sites')
            require((a+b,a-b)==(15*y-x,5*y-3*x),'outputs')
            left.add(a+b)
            right.add(a-b)
            count+=1
        require(len(left)==len(right)==len(v)**2,'injection')
    print('Checked both target injections and all four site identities on',count,'digit pairs')
if __name__=='__main__':
    certificate()
    tiny()
