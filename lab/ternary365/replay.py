"""Audit the finite study and optionally run the proof, controls and exhaustive search."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse, hashlib, json, math, os, re, subprocess as sp, sys
root=Path(__file__).resolve().parent
required=set("""
EndpointCharge.lean EndpointCharge.pdf EndpointCharge.tex Exhaustion.tex README.md
advance.py axioms.txt baseline.cpp control.cpp controls.txt cuts.cpp lean-toolchain
replay.py results.json resume.cpp
""".split())

def check(x,msg):
    if not x:raise RuntimeError(msg)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def text(name):
    return (root/name).read_text(encoding="utf8")

def decode(raw):
    def unique(pairs):
        result=dict(pairs)
        check(len(result)==len(pairs),'duplicate JSON key')
        return result
    def invalid(token):
        raise RuntimeError('non-integer token '+token)
    return json.loads(raw,object_pairs_hook=unique,parse_float=invalid,parse_constant=invalid)

def manifest(raw):
    seen=set()
    for line in raw.splitlines():
        match=re.fullmatch(r'([0-9a-f]{64})  (.+)',line)
        check(match,'malformed manifest entry')
        h,name=match.groups()
        check(name in required and name not in seen,'unexpected or duplicate manifest path '+name)
        p=root/name
        check(p.resolve(strict=True)==p and sha(p)==h,name)
        seen.add(name)
    check(seen==required,'incomplete manifest')

def counts(row,ceiling,label):
    check(isinstance(row,list) and len(row)==5 and
          all(type(x) is int and 0<=x<2**64 for x in row),('count type or width',label))
    masks,prefixes,roots,tails,calls=row
    check(masks<=ceiling and prefixes<=calls and roots<=tails,('count bounds',label))
    check((masks or not calls) and (prefixes or not roots) and (roots or not tails),
          ('orphan counts',label))

def check_shard(row,k,mask):
    d=k-8+bin(mask).count('1')
    counts(row,math.comb(24,d) if 0<=d<=24 else 0,(k,mask))

def check_paper(record,tex):
    # Check the exact rows printed in the paper, including their labels and sum.
    expected=[]
    for i,row in enumerate(record['rows']+[record['totals']]):
        label='All' if i==16 else str(i)
        expected.append(label+' & '+' & '.join(f'{x:,}' for x in row[:4])+r'\\')
    check([s.strip() for s in tex.splitlines() if re.match(r'^\s*(?:[0-9]+|All)\s*&',s)]==expected,
          'paper table disagrees with results')

def validate(record):
    check(isinstance(record,dict) and set(record)=={'budget','rows','subsets','totals','sources','comparison'},
          'result keys')
    check(type(record['budget']) is int and record['budget']==15,'budget')
    rows=record['rows']
    check(isinstance(rows,list) and len(rows)==16,'rows')
    for k,row in enumerate(rows):
        counts(row,math.comb(32,k),k)
    check(record['sources']=={p:sha(root/p) for p in ('cuts.cpp','resume.cpp','control.cpp','EndpointCharge.lean')},'source hash')
    check(isinstance(record['subsets'],dict) and set(record['subsets'])==set(map(str,range(10,16))),
          'missing or mislabeled rows')
    for k in range(10,16):
        cells=record['subsets'][str(k)]
        check(isinstance(cells,list) and len(cells)==256,'incomplete shard')
        for m,c in enumerate(cells):
            check_shard(c,k,m)
        check(list(map(sum,zip(*cells)))==rows[k],('shard mismatch',k))
    counts(record['totals'],2**32,'totals')
    check(record['totals']==list(map(sum,zip(*rows))),'totals')
    check(isinstance(record['comparison'],list) and len(record['comparison'])==10,'low controls')
    for k,low in enumerate(record['comparison']):
        counts(low,math.comb(32,k),('control',k))
        check(low[0]==rows[k][0] and low[1]>=rows[k][1] and low[2:4]==rows[k][2:4]
              and low[4]>=rows[k][4],
              ('earlier pruning',k))
    check_paper(record,text('Exhaustion.tex'))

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
    check(len(lines)==last-first+3 and lines[-1]==marker,'length or completion marker')
    check(lines[0]=='left_budget candidates allowed_prefixes tail_roots tail_calls prefix_calls',
          'column labels')
    for k,line in enumerate(lines[1:-1],first):
        index,*values=map(int,line.split())
        check(index==k and len(values)==5,k)
        counts(values,math.comb(32,k),k)
        assertRows.append(values)
    return assertRows

def test_restart(split,directory,expected):
    """The last mask is present but the worker did not report success."""
    args=(sys.executable,'-B','advance.py',split,directory,'15','10','10','--workers','256')
    path=directory/'b15-k10-w00-of-256.json'
    run(*args)
    good=decode(path.read_text(encoding='utf8'))
    check(good['exit']==0 and good['rows']=={'0':expected} and any(expected),'first worker run')
    interrupted=dict(good,exit=None,rows={'0':[0]*5})
    path.write_text(json.dumps(interrupted),encoding='utf8')
    run(*args)
    retried=decode(path.read_text(encoding='utf8'))
    check(retried['exit']==0 and retried['rows']==good['rows'],'worker did not recompute')
    print('PASS incomplete exit requires a fresh computation')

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
        test_restart(split,Path(td)/'checkpoints',record['subsets']['10'][0])
        baseline=path('baseline')
        compile_cpp('baseline.cpp',baseline)
        last=9 if full else 6
        rows=parse(run(baseline,'15','0',str(last)),0,last,'PARTIAL')
        check(rows==record['comparison'][:last+1],'baseline comparison')
        print('PASS baseline rows k = 0 through',last)
        compile_cpp("cuts.cpp",s)
        if full:
            rows=parse(run(s,'15'),0,15,'EXHAUSTED')
            check(rows==record['rows'],'full search count')
            print('PASS complete unsharded replay of budget 15')
        else:
            rows=parse(run(s,'15','0','6'),0,6,'PARTIAL')
            check(rows==record['rows'][:7],'k=0..6 replay')
            print('PASS unsharded replay of rows k = 0 through 6')

def checkpoint(raw,k,budget,pins,keys):
    """Validate one resumable row. Never turn unfinished work into a completed receipt."""
    src=decode(raw)
    check(isinstance(src,dict) and src.get('pins')==pins and type(src.get('k')) is int and
          src['k']==k and type(src.get('budget')) is int and src['budget']==budget,'source or command drift')
    check('exit' in src and (src['exit'] is None or type(src['exit']) is int and src['exit']==0),
          'invalid exit')
    rows=src.get('rows')
    expected=set(map(str,keys))
    check(isinstance(rows,dict) and set(rows)<=expected,'unknown mask')
    for key,row in rows.items():
        check_shard(row,k,int(key))
    if src['exit']==0:
        check(set(rows)==expected,'incomplete successful row')
    return src

def test_rejections(rec):
    from copy import deepcopy
    n=0
    def reject(reason,fn,*args):
        nonlocal n
        try:
            fn(*args)
        except RuntimeError as e:
            check(reason in str(e),('unexpected rejection',e))
            n+=1
        else:
            raise RuntimeError('accepted invalid receipt '+reason)
    lines=text('SHA256SUMS').splitlines()
    reject(lines[0][66:],manifest,'0'*64+lines[0][64:])
    reject('duplicate manifest',manifest,'\n'.join([lines[0],*lines]))
    reject('incomplete manifest',manifest,'\n'.join(l for l in lines if not l.endswith('  baseline.cpp')))
    reject('malformed manifest',manifest,lines[0].replace('  ',' *',1))
    reject('duplicate JSON',decode,'{"rows":{"0":[],"0":[]}}')
    reject('non-integer',decode,'{"k":1.0}')
    for path,value,reason in [
        (('comparison',0),[0]*4,'width'),(('comparison',1,1),-1,'type'),
        (('comparison',1,4),7,'earlier pruning'),
        (('subsets','10',0,0),277,'count bounds'),
        (('subsets','10',0,0),False,'type'),(('subsets','10'),[],'incomplete shard'),
        (('rows',1),[8,0,0,1,8],'orphan'),(('totals',0),0,'orphan')]:
        changed=deepcopy(rec)
        cursor=changed
        for step in path[:-1]:
            cursor=cursor[step]
        cursor[path[-1]]=value
        reject(reason,validate,changed)
    reject('paper table',check_paper,rec,text('Exhaustion.tex').replace('1,816,251,983','1,816,251,984'))
    valid=dict(k=10,budget=15,pins={'exe':'sample'},exit=0,rows={'0':rec['subsets']['10'][0]})
    args=(10,15,valid['pins'],[0])
    check(checkpoint(json.dumps(valid),*args)==valid,'positive control')
    for change,msg in [({'exit':False},'invalid exit'),({'rows':{}},'incomplete successful'),
                       ({'rows':{'00':[0]*5}},'unknown mask'),({'k':9},'command drift')]:
        reject(msg,checkpoint,json.dumps(dict(valid,**change)),*args)
    print('PASS rejected',n,'invalid inputs')

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    mode=ap.add_mutually_exclusive_group()
    mode.add_argument("--quick",action="store_true")
    mode.add_argument("--full",action="store_true")
    mode.add_argument("--test",action="store_true",help="exercise receipt rejection tests")
    opt=ap.parse_args()
    manifest(text('SHA256SUMS'))
    rec=decode(text('results.json'))
    validate(rec)
    print('PASS 16 rows, 1536 prefix cells, 10 comparisons and the paper table. Exhaustion requires --full.')
    if opt.test:
        test_rejections(rec)
    if opt.quick or opt.full:
        check_proof()
        exercise(rec,opt.full)
