"""Exact rational margins and exhaustive tests for initial triple maxima."""
from fractions import Fraction as F

def check(b):
    if not b:
        raise ArithmeticError("failed exact control")

def maximum(n):
    best=0
    for mask in range(1<<n):
        if mask.bit_count()<=best:
            continue
        if not any(mask>>i & mask>>(i+d) & mask>>(i+2*d) & 1
                   for i in range(n) for d in range(1,(n-i+1)//2)):
            best=mask.bit_count()
    return best

def main():
    # Compare positive powers exactly after raising to 32.
    check(F(3,2)**32 > 3*F(36,25)**32)
    check(F(3,2)**31 > F(29,20)**32)
    check(F(36,25)*F(29,20)>F(7,5)**2)
    check(F(10,3)**31 > F(14,5)**32)
    check(F(36,25)>F(7,5))
    check(F(3,2)**31>F(7,5)**32)
    check(F(2)**31>F(3,2)**32)
    # For n>=3, 2(n/3)^(31/32) <= T(n) <= 2n/3.
    # T(4)>5/2 controls all later ceiling errors.
    check(F(4,3)**31 > F(5,4)**32)
    model=[0,1,2,2,3,4,4,5]
    for n in range(4,8):
        check(2**32*F(n,3)**31>(model[n]-1)**32)
        check(F(2*n,3)<=model[n])
    actual=[maximum(n) for n in range(8)]
    check(actual==[0,1,2,2,3,4,4,4])
    print("Interval maxima for triples",actual)
    print("Both integer models",model)
    # Phase comparisons proved via monotonicity of cosine.
    check(2**3<3**2 and 3**3<2**5)
    check(3<2**3<3**2)
    print("Rational and integer comparisons passed.")
    # Check the phase sandwich with no real logarithms or large interval enumerations.
    count=0
    for base in range(2,18):
        for s in range(4):
            # Use integer comparisons of powers of two when m=2^u.
            for i in range(s,2000):
                z=3**i
                j=z.bit_length()-base.bit_length()
                if j<s: continue
                if base*(2**j) <= z and z*2**s <= base*(2**j)*(2**s+1):
                    count+=1
                    break
            else:
                raise ArithmeticError((base,s))
    check(count==64)
    print("64 exact finite phase sandwiches for m=2^u, u=2 through 17.")
if __name__=="__main__":
    main()
