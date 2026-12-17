"""Finite controls for the splice lemma. Uses no extremal-function oracle."""
def ap(bits, k):
    for d in range(1, (bits.bit_length()-1)//(k-1)+1):
        starts = bits
        for i in range(1,k):
            starts &= bits >> (i*d)
            if not starts:
                break
        if starts:
            return ((starts & -starts).bit_length()-1,d)
    return None


def sample(k,n):
    p = 15
    for j in range(6):
        width = min(k-1,4*2**j)
        p |= ((1<<width)-1) << (2*n*2**j)
    assert not ap(p,k)
    return p


def main():
    assert __debug__
    total = 0
    for k,n in [(5,6),(6,5),(7,4),(11,3)]:
        p = sample(k,n)
        rows = 0
        counter = None
        for h in range((n+3)//2,11):
            for s in range(1<<h):
                if ap(s,k):
                    continue
                f = s | ((p>>(2*h))<<(2*h))
                assert (f & ((1<<h)-1))==s and f>>(2*h)==p>>(2*h)
                assert not ap(f,k)
                assert f.bit_count()+ (p & ((1<<(2*h))-1)).bit_count()==p.bit_count()+s.bit_count()
                rows += 1
                if counter is None and ap(s | ((p>>h)<<h),k):
                    counter = h,s,ap(s | ((p>>h)<<h),k)
        total += rows
        print('k',k,'n',n,'admissible seeds',rows,'unbuffered counterexample (H,mask,(a,d))',counter)
    print('Total seeds',total)
    for t in range(1,21):
        k=6*t+3
        n=4 if k==9 else 3
        h=3*k-1
        s=(1<<h)-1
        for x in [k-1,2*k-1,2*k,2*k+1]:
            s ^= 1<<x
        p=sample(k,n)
        f=s|((p>>(2*h))<<(2*h))
        assert not ap(f,k)
        assert (f & ((1<<(2*k-1))-1)).bit_count()==2*k-2
        assert (f & ((1<<h)-1)).bit_count()==3*k-5
    print('Two-prefix counts and freeness checked through k=123. Finite only.')


if __name__=='__main__':
    main()
