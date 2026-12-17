"""Rebuild the proof from source plus Lean's standard library, then run independent finite controls."""
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib, os, re, subprocess, sys

HERE = Path(__file__).resolve().parent
TOOL = "leanprover/lean4:v4.35.0"
MODULES = ["Uniform", "Bands", "Estimates", "Infinite"]
NAMES = ["unbounded", "no_triple", "all_cuts", "uniform_escape", "memory_bound", "nine_test"]

def require(test, msg):
    if not test:
        raise RuntimeError(msg)

def free(a):
    return all(2*y-x not in a for x in a for y in a if x < y)

def check_small():
    # Enumerate every admissible subset, first by cardinality-vs-prefix.
    # The recursion tests potential middles directly and only adds a new maximum.
    r = [0]*23
    solutions = {i: [] for i in range(23)}
    def visit(a, start):
        for n in range(start,23):
            if len(a)>r[n]:
                r[n] = len(a)
                solutions[n].clear()
            if len(a)==r[n]:
                solutions[n].append(a)
        for z in range(start,22):
            if not any(2*y-z in a for y in a):
                visit(a|{z},z+1)
    visit(frozenset(),0)
    seen = 0
    for m in [1,2]:
        for old in solutions[m]:
            for patch in solutions[9*m]:
                new = old | {2*m+x for x in patch if x < m or x >= 4*m}
                require(free(new),"mixed triple")
                require(len(new) >= len(old)+r[9*m]-3*r[m],"extension")
                b = max(r[x]+2*r[m-x] for x in range(m+1))
                e = max(0,(4*b+r[m]-15*len(old)+14)//15)
                for n in range(m,11*m+1):
                    require(4*r[n] <= 15*(sum(x<n for x in new)+e+9*r[m]-r[9*m]),"cut")
                    seen += 1
        for x in range(m):
            for y in [*range(2*m,3*m),*range(6*m,11*m)]:
                require(not (2*m<=2*y-x<3*m or 6*m<=2*y-x<11*m),"guard")
        require(not free({2*m,6*m,10*m}),"uncoupled counterexample")
    require(Fraction(4,15)-Fraction(1,62)==Fraction(233,930)>Fraction(1,4),"gain")
    print("Exact r(0)..r(22)",r)
    print("PASS",seen,"cut comparisons over all optimal pairs for M = 1, 2")
    print("PASS uncoupled negative controls and rational gain")

def main():
    require((HERE/"lean-toolchain").read_text().strip()==TOOL,"toolchain mismatch")
    with TemporaryDirectory(dir=HERE) as td:
        work=Path(td)
        env=dict(os.environ, LEAN_PATH=str(work),LEAN_NUM_THREADS="1")
        def lean(*args):
            res=subprocess.run(["lean","+"+TOOL,*args],cwd=work,env=env,encoding="utf8",stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            print(res.stdout.strip(),flush=True)
            res.check_returncode()
            return res.stdout
        require("version 4.35.0," in lean("--version"),"Lean version")
        outputs={}
        for stem in MODULES+["Adaptive","Packing","Offsets","OffsetBound"]:
            name=stem+".lean"
            src=(HERE/name).read_bytes()
            require(not re.search(rb"\b(sorry|admit|native_decide|unsafe|axiom)\b",src),name)
            if stem=="Uniform":
                oid=hashlib.sha1(b"blob "+str(len(src)).encode()+b"\0"+src).hexdigest()
                require(oid=="4f1c939e134587a80feb562a3bca1cabeae1618d","baseline changed")
            print(name,hashlib.sha256(src).hexdigest(),flush=True)
            (work/name).write_bytes(src)
            out=lean("-j1","-DwarningAsError=true","-o",stem+".olean",name)
            outputs[stem]=out
            require(src==(HERE/name).read_bytes(),"source changed")
        for n in NAMES:
            require(outputs["Infinite"].count("'TwoBands."+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]")==1,n)
        for stem,ns,expected in [("Adaptive","Adaptive",10),("Packing","PrefixPacking",2),("Offsets","PrefixPacking",3),("OffsetBound","PrefixPacking",3)]:
            source=(HERE/(stem+".lean")).read_text(encoding="utf8")
            names=re.findall(r"^#print axioms (\w+)",source,re.M)
            require(len(set(names))==expected,"unexpected theorem count")
            for name in names:
                lines=[line for line in outputs[stem].splitlines() if line.startswith("'"+ns+"."+name+"' depends on axioms: ")]
                require(len(lines)==1 and lines[0].split(": ")[-1] in {"[propext, Quot.sound]","[propext, Classical.choice, Quot.sound]"},name)
    print("PASS six fixed-scale and eighteen adaptive theorem dependency reports",flush=True)
    subprocess.run([sys.executable,"-I","-B",str(HERE/"controls.py")],check=True)
    check_small()
if __name__=="__main__":
    main()
