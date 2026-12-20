"""Independent checks on consecutive integer gaps and the square transfer."""
from itertools import combinations, accumulate

def square_at_end(gaps):
    return any(sum(gaps[-k:]) == sum(gaps[-2*k:-k]) for k in range(1,len(gaps)//2+1))

def profiles(pruned):
    counts=[0]*18
    def visit(gaps,total):
        k=len(gaps)
        counts[k]+=1
        if k==17:
            raise ArithmeticError(("counterexample", gaps))
        left=16-k
        reserve=(left-left.bit_count()) if pruned else 0
        for d in range(17-total-reserve):
            step=gaps+(d,)
            if not square_at_end(step):
                visit(step,total+d)
    visit((),0)
    return counts

def main():
    counts=profiles(True)
    expected=[1,2,9,22,46,63,115,125,140,135,202,222,203,172,88,29,2,0]
    if counts!=expected:
        raise ArithmeticError(counts)
    print("Prefixes with pruning",counts,"total",sum(counts))
    plain=profiles(False)
    print("Prefixes without pruning",plain,"total",sum(plain))
    y=list(accumulate([0,1,0,2,0,1,0,3,1,0,1,4,1,0,2,0,1],initial=0))
    if y[-1]!=17: raise ArithmeticError(y)
    triples=0
    for i,j,k in combinations(range(18),3):
        triples+=1
        err=y[i]+y[k]-2*y[j]
        if abs(err)>17 or (i+k==2*j and not err):
            raise ArithmeticError((i,j,k))
    print("Sharpness witness checked on",triples,"triples")
    for t in range(17):
        a,u=divmod(t,8)
        b,c=divmod(u,4)
        if 7-a-b-c<1: raise ArithmeticError(t)
    print("All 17 remainder classes passed.")
if __name__=="__main__":
    main()
