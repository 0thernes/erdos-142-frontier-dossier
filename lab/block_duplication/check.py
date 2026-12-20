"""Exhaustive integer controls for the fold and the packing estimate."""
from collections import Counter
from functools import lru_cache
from itertools import product, combinations
from pathlib import Path
import json

def mask(v):
    return sum(1 << x for x in set(v))

@lru_cache(None)
def aps(k,n):
    return tuple(mask(range(a,a+k*d,d)) for d in range(1,n) for a in range(n-(k-1)*d))

@lru_cache(None)
def ranks(k,N):
    forbid=[[] for _ in range(N)]
    for edge in aps(k,N):
        forbid[edge.bit_length()-1].append(edge)
    r=[0]*(N+1)
    def visit(n,s):
        r[n]=max(r[n],s.bit_count())
        if n==N:return
        visit(n+1,s)
        w=s|(1<<n)
        if all(w&e!=e for e in forbid[n]): visit(n+1,w)
    visit(0,0)
    return r

def balanced(v,b):
    if v[0]==v[1]==v[2]:return False
    totals={}
    for i in range(len(v)):
        for j in range(i,len(v)):
            bucket=totals.setdefault(i+j,set())
            m=v[i]+v[j]
            if any(abs(m-t) not in (0,b) for t in bucket):return False
            bucket.add(m)
    return True

def admissible_words(k):
    for word in product((0,1),repeat=k-1):
        if min(word)==max(word):continue
        E=[0]
        for v in word:E.append(E[-1]+v)
        if all(max(Q)-min(Q)<=1 for a in range(1,k) for Q in
               [[E[i+a]-E[i] for i in range(k-a)]]):
            yield tuple(E)

def patterns(k,n,b,words):
    # Generate the two slopes before imposing any equal-sum tests.
    for E in words:
        for a in range(1-n,n-b):
            z=[i*a+b*j for i,j in enumerate(E)]
            for x in range(-min(z),n-max(z)):
                v=tuple(y+x for y in z)
                if v[0]==v[1]==v[2]:continue
                assert balanced(v,b)
                yield v

def fold(x,b):
    return x-b*((x+b)//(2*b))

def check():
    checks=Counter()
    examples=[]
    rows=[]
    for k in range(3,7):
        r=ranks(k,20)
        words=list(admissible_words(k))
        for n in range(1,11):
            A=[s for s in range(1<<n) if all(s&e!=e for e in aps(k,n))]
            assert max(map(int.bit_count,A))==r[n]
            for b in range(1,n+3):
                d=min(n%b,b-n%b)
                patterns1=set(patterns(k,n,b,words))
                if n<=5:
                    patterns2={v for v in product(range(n),repeat=k)
                               if balanced(v,b) and not all(v[i]+v[i+2]==2*v[i+1] for i in range(k-2))}
                    assert patterns1==patterns2,(k,n,b,patterns2-patterns1)
                    checks['direct_tuple_trials']+=n**k
                edges=set(map(mask,patterns1))
                if b==n:
                    cyclic={mask((x+i*h)%n for i in range(k)) for x in range(n) for h in range(1,n)}
                    assert all(any(s&e==e for e in edges)==any(s&e==e for e in cyclic) for s in A)
                    checks['cyclic_comparisons']+=len(A)
                @lru_cache(None)
                def packing(s):
                    return max([0]+[1+packing(s^e) for e in edges if s&e==e])
                @lru_cache(None)
                def cover(s):
                    for e in edges:
                        if s&e==e:
                            return 1+min(cover(s^(1<<i)) for i in range(n) if (e>>i)&1)
                    return 0
                best=0
                mn=r[n]
                for s in A:
                    t=cover(s)
                    m=packing(s)
                    assert m<=t<=k*m
                    assert 2*(s.bit_count()-t)<=r[2*n]+r[d]
                    if s.bit_count()==r[n]:mn=min(mn,m)
                    checks['packing_checks']+=1
                    if t:continue
                    checks['clean_checks']+=1
                    best=max(best,s.bit_count())
                    lift=[x for x in range(2*n+b) if (s>>fold(x,b))&1]
                    assert len(lift)==2*s.bit_count()
                    S=set(lift)
                    for a,c in combinations(lift,2):
                        assert not all(a+j*(c-a) in S for j in range(2,k))
                    trimmed=sum(x<2*n for x in lift)
                    assert trimmed<=r[2*n]
                    assert 2*s.bit_count()-trimmed<=r[d]
                if 2*best>r[2*n]:examples.append((k,n,b,best,r[2*n]))
                rows.append([k,n,b,r[n],r[2*n],best,mn,r[d]])
        # Count all close pairs in every word by the three-coordinate injection.
        for E in words:
            for i,j in combinations(range(k),2):
                assert any((j-i)*(E[h]-E[i])!=(h-i)*(E[j]-E[i]) for h in range(k))
                checks['non_collinear_extensions']+=1
    assert examples and (3,2,3,2,3) in examples
    # Negative control. Requiring distinct labels misses the obstruction at b=1.
    v=(0,0,1)
    assert balanced(v,1) and len(set(v))<3 and 2*ranks(3,20)[2]>ranks(3,20)[4]
    print('Rejected distinct-label and zero-boundary replacements.')
    print(dict(checks),len(rows),'parameter cases')
    return dict(counts=dict(checks),boundary_examples=examples,
                columns=['k','n','b','r(n)','r(2n)','max clean','min packing at rank','boundary rank'],rows=rows)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions.')
    data=check()
    out=Path(__file__).with_name('checks.json')
    raw=(json.dumps(data,sort_keys=True,separators=(',',':'))+'\n').encode()
    if out.exists():assert raw==out.read_bytes()
    else:out.write_bytes(raw)
    print('PASS')
