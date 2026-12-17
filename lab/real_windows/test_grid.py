"""Exact examples of the recursive grid, independent of Lean. Python 3.10+."""
from fractions import Fraction as F
from math import ceil,isqrt
import json

def require(ok,msg):
    if not ok:raise AssertionError(msg)

def primes(k):
    sieve=bytearray([1])*(k+1)
    for n in range(2,isqrt(k)+1):
        if sieve[n]:sieve[n*n::n]=bytes((k-n*n)//n+1)
    return [p for p in range(2,k+1) if sieve[p]]

def exchange(k,S):
    H=k
    original=len(S)
    seed=S[-1]
    reserve=F(0)
    steps=[]
    while len(S)>1:
        p,r=S[-1],S[0]
        D=p-r
        require(0<2*D<=H,(k,H,D))
        a=F(k,p)
        delta=F(k,r)-a
        J=ceil(F(4*H,D))
        require(F(D,k)<=delta<=F(4*D,k) and F(4*H,k)<=J*delta,(k,H,p,r))
        v=J*a
        reserve+=v
        left=[x for x in S if 2*x<=p+r]
        right=S[len(left):]
        U=max((left,right),key=len)
        # The analytic proof uses 40 log(H/D) >= 20.
        require(v+F(16*D,len(U))<=20+F(16*H,len(S)),(k,H,D,len(S)))
        steps.append((a,delta,J))
        S=U
        H=D
    require(F(4*H,k)<=F(4,original),'mesh')
    require(reserve<=40*k.bit_length()+F(16*k,original),'threshold')
    for offset in [0,F(1,13),1,17,F(k,7),k,F(k**2,37)]:
        T=reserve+offset
        a0=F(k,seed)
        L=(offset//a0)*a0
        for a,delta,J in steps:
            L+=J*a
            reserve-=J*a
            swaps=(T-reserve-L)//delta
            require(0<=swaps<=J,('swap',swaps,J))
            L+=swaps*delta
            require(L<=T-reserve<L+delta,'exchange')
        require(reserve==0 and L<=T<=L+F(4,original),'final')
        reserve=T-offset
    return len(steps)

def main():
    grids=0
    depths=[]
    for k in [8,12,16,31,100,257,1024,4096,9999,65536,100003]:
        pl=primes(k)
        for d in [2,6,10,14,26,50]:
            y=k//(d+1)
            S=[p for p in pl if d*y<p<=(d+1)*y]
            if not S or 2*S[0]<k:continue
            depths.append(exchange(k,S))
            grids+=1
    print(json.dumps(dict(exchanges=sum(depths),grids=grids,targets=7*grids,
                          max_depth=max(depths),max_k=100003),sort_keys=True))

if __name__=='__main__':main()
