"""Audit the finite study and optionally run the proof, controls and exhaustive search."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse, hashlib, json, math, os, subprocess as sp
root=Path(__file__).resolve().parent

def check(x,msg):
    if not x:raise RuntimeError(msg)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def text(name):
    return (root/name).read_text(encoding="utf8")

def validate(record):
    check(record['budget']==15,'budget')
    rows=record['rows']
    check(len(rows)==16,'rows')
    for k,row in enumerate(rows):
        check(len(row)==5 and all(type(x)==int and x>=0 for x in row),k)
        check(row[0]<=math.comb(32,k) and row[1]<=row[4] and row[2]<=row[3],k)
    check(record['sources']=={p:sha(root/p) for p in ('cuts.cpp','resume.cpp','control.cpp','EndpointCharge.lean')},'source hash')
    check(len(record['subsets'])==6,'missing rows')
    for k in range(10,16):
        cells=record['subsets'][str(k)]
        check(len(cells)==256,'incomplete shard')
        for m,c in enumerate(cells):
            check(len(c)==5 and all(type(x)==int and x>=0 for x in c),('bad shard',k,m))
            check(c[0]<=math.comb(24,k-8+bin(m).count('1')),('mask ceiling',k,m))
        check(list(map(sum,zip(*cells)))==rows[k],('shard mismatch',k))
    check(record['totals']==list(map(sum,zip(*rows))),'totals')
    for k,low in enumerate(record['comparison']):
        check(low[0]==rows[k][0] and low[2:4]==rows[k][2:4],('earlier pruning',k))
    check(len(record['comparison'])==10,'low controls')
    print('PASS all 16 rows, 1536 prefix cells and 10 comparisons. Exhaustion requires running --full.')

def run(*args,input=None):
    return sp.check_output(args,cwd=root,input=input,text=True,encoding='utf8')

def check_proof():
    check('version 4.35.0,' in run("lean","--version"),'toolchain')
    got=run("lean","-j1","-DwarningAsError=true","EndpointCharge.lean")
    check(got.splitlines()==text("axioms.txt").splitlines(),'axioms')
    print("PASS Lean 4.35.0 with warnings treated as errors")

def compile_cpp(source,target):
    run(os.environ.get("CXX","g++"),"-std=c++20","-O3","-mpopcnt",source,"-o",target)

def parse(out,first,last,marker):
    assertRows=[]
    lines=out.splitlines()
    check(lines[-1]==marker and len(lines)==last-first+3,'length or completion marker')
    for k,line in enumerate(lines[1:-1],first):
        index,*values=map(int,line.split())
        check(index==k and len(values)==5,k)
        assertRows.append(values)
    return assertRows

def exercise(record,full):
    with TemporaryDirectory(dir=root) as td:
        def path(stem):return Path(td)/(stem+('.exe' if os.name=='nt' else ''))
        ctl=path("control");s=path("cuts");split=path("slices")
        compile_cpp("control.cpp",ctl)
        check(run(ctl).splitlines()==text('controls.txt').splitlines(),'literal checks')
        print(text('controls.txt').strip())
        compile_cpp("resume.cpp",split)
        for k in (10,14,15):
            line=run(split,'15',str(k),input='0\n')
            result=list(map(int,line.split()))
            check(result==[15,k,0]+record['subsets'][str(k)][0],('sample',k))
        print('PASS three fixed eight-bit prefixes')
        compile_cpp("cuts.cpp",s)
        if full:
            rows=parse(run(s,'15'),0,15,'EXHAUSTED')
            check(rows==record['rows'],'full search count')
            print('PASS complete unsharded replay of budget 15')
        else:
            rows=parse(run(s,'15','0','6'),0,6,'PARTIAL')
            check(rows==record['rows'][:7],'k=0..6 replay')
            print('PASS unsharded replay of rows k = 0 through 6')

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    mode=ap.add_mutually_exclusive_group()
    mode.add_argument("--quick",action="store_true")
    mode.add_argument("--full",action="store_true")
    opt=ap.parse_args()
    manifest={line[66:]:line[:64] for line in text('SHA256SUMS').splitlines()}
    required={'cuts.cpp','resume.cpp','control.cpp','EndpointCharge.lean','replay.py','results.json','EndpointCharge.pdf','EndpointCharge.tex','Exhaustion.tex','lean-toolchain','axioms.txt','controls.txt'}
    check(required<=set(manifest),'manifest coverage')
    for name,h in manifest.items():
        check(Path(name).name==name and sha(root/name)==h,name)
    rec=json.loads(text('results.json'))
    validate(rec)
    if opt.quick or opt.full:
        check_proof()
        exercise(rec,opt.full)
