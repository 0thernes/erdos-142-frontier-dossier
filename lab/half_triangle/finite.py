"""Exact independent enumeration. Python 3.10+, no outside packages."""
import sys
from pathlib import Path
from math import comb

def benchmark(k, limit):
    # Enumerate every admissible subset by increasing largest element.
    masks = [(0,0,0)]  # bits, cardinality, sum of 2*x+1
    all_costs = [[0]]
    for x in range(limit):
        bad = [sum(1 << (x-j*d) for j in range(1,k))
               for d in range(1, x//(k-1)+1)]
        nxt = [(s | (1<<x),h+1,c+2*x+1) for s,h,c in masks
               if all((s & b) != b for b in bad)]
        masks.extend(nxt)
        least = [0] + [None]*x
        for _,h,c in masks:
            if h == len(least):
                least.append(c)
            elif least[h] is None or c<least[h]:
                least[h]=c
        while least[-1] is None:
            least.pop()
        assert None not in least
        if x+1<k:
            assert len(masks)==sum(comb(x+1,h) for h in range(x+2))
        if x<12:
            # A direct predicate, with no pruning or bit-pattern table.
            raw = [tuple(i for i in range(x+1) if (s>>i)&1)
                   for s in range(1<<(x+1))]
            valid = [v for v in raw if not any(all(a+j*d in v for j in range(k))
                      for a in v for d in range(1,(x-a)//(k-1)+1))]
            assert len(valid)==len(masks)
            assert least==[min(sum(2*i+1 for i in v) for v in valid if len(v)==h)
                           for h in range(1+max(map(len,valid)))]
        all_costs.append(least)
    return all_costs

def main():
    if not __debug__:
        raise SystemExit("Run without Python optimization")
    rows=['k\tn\tr(n)\tr(2n)\th\tH\tbase\tloss\tgain']
    tested=strict=equal=0
    for k in (3,4,5,6):
        c=benchmark(k,20)
        r=[len(v)-1 for v in c]
        for N in range(1,21):
            for n in range(1,N+1):
                for h in range(1,r[n]+1):
                    v=r[n]*c[N][h]
                    assert v<=n*h*h
                    if n<k:
                        assert v==n*h*h
                    tested+=1
                    strict+=v<n*h*h
                    equal+=v==n*h*h
        for n in range(1,11):
            S,R=r[n],r[2*n]
            h=(R+1)//2
            H=4*n*h-c[2*n][h]
            gain=H-3*n*h
            peak=max(2*n*j-x for j,x in enumerate(c[n]))
            assert 2*gain>=n*(S-h) and H<=peak+2*n*h
            rows.append('\t'.join(map(str,(k,n,S,R,h,H,3*n*h,2*S-R,gain))))
    text='\n'.join(rows)+'\n'
    f=Path(__file__).with_name('finite.tsv')
    if sys.argv[1:]==['--write']:
        f.write_text(text,encoding='utf8',newline='\n')
    assert f.read_text(encoding='utf8')==text
    print('Inequalities',tested,'strict',strict,'equal',equal)
    print('Matched',len(rows)-1,'half-cardinality rows. Direct predicate checked through length 12.')

if __name__=='__main__':
    main()
