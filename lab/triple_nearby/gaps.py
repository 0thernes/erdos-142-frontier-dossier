# SPDX-License-Identifier: Apache-2.0
"""Independent positions of short gaps among all maximizers (finite evidence)."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'triple_cutoff'))
from compare import ap3, maxima, bits, require

def gaps(x, d):
    return x & (x >> d)

def dist(x,y):
    if x and y:
        return min(abs(i-j) for i in bits(x) for j in bits(y))
    return 999

def probe(n):
    hosts = maxima(n, ap3(n), (1<<n)-1, retain_all=True)
    one, two = 0, 0
    each = []
    for x in hosts:
        a,b = gaps(x,1), gaps(x,2)
        one |= a
        two |= b
        each.append(dist(a,b))
    across = dist(one,two)
    require(across <= min(each))
    if n <= 16:
        allfree = []
        for mask in range(1<<n):
            if all(not ((mask >> (2*d)) & (mask >> d) & mask) for d in range(1,(n+1)//2)):
                allfree.append(mask)
        opt = max(x.bit_count() for x in allfree)
        require(set(hosts)=={x for x in allfree if x.bit_count()==opt}, n)
    return n, hosts[0].bit_count(), len(hosts), across, min(each), max(each), each.count(999)

if __name__ == '__main__':
    print('n b maxima across best_same worst_same incomplete')
    for n in range(3,39):
        print(*probe(n),flush=True)
