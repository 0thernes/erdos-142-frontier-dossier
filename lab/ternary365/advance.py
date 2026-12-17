"""Run disjoint eight-bit prefixes. Resume by validating all receipts and requesting missing masks."""
import argparse, hashlib, json, os, subprocess, time
from pathlib import Path

base=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument('executable',type=Path)
parser.add_argument('results',type=Path)
parser.add_argument('budget',type=int)
parser.add_argument('start',type=int)
parser.add_argument('stop',type=int)
parser.add_argument('--workers',type=int,default=1)
parser.add_argument('--worker',type=int,default=0)
args=parser.parse_args()
if not 0<=args.worker<args.workers or not 0<=args.start<=args.stop<=args.budget<=15:raise ValueError(args)
exe=args.executable.resolve()
out=args.results.resolve()
out.mkdir(parents=True,exist_ok=True)
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
pins={p.name:digest(p) for p in (base/'cuts.cpp',base/'resume.cpp',exe)}
def store(path,data):
    temp=path.with_suffix('.tmp')
    with temp.open('wb') as f:
        f.write((json.dumps(data,sort_keys=True)+'\n').encode())
        f.flush()
        os.fsync(f.fileno())
    for retry in range(200):
        try:
            temp.replace(path)
            return
        except PermissionError:
            time.sleep(0.05)
    temp.replace(path)
for k in range(args.start,args.stop+1):
    path=out/('b%02d-k%02d-w%02d-of-%02d.json'%(args.budget,k,args.worker,args.workers))
    src=json.loads(path.read_text()) if path.exists() else dict(pins=pins,k=k,budget=args.budget,rows={})
    if src['pins']!=pins or src['k']!=k or src['budget']!=args.budget:raise ValueError('source or command drift')
    rows=src['rows']
    keys=list(range(args.worker,256,args.workers))
    for key,row in rows.items():
        if int(key) not in keys or len(row)!=5 or not all(isinstance(x,int) and x>=0 for x in row):raise ValueError('bad row')
    todo=[m for m in keys if str(m) not in rows]
    if todo or src.get('exit')!=0:
        proc=subprocess.Popen([str(exe),str(args.budget),str(k)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
        src.update(pid=proc.pid,started=time.ctime(),exit=None)
        store(path,src)
        print(path,proc.pid,len(todo),'pending',flush=True)
        proc.stdin.write(''.join(str(i)+'\n' for i in todo));proc.stdin.close()
        for i in todo:
            line=proc.stdout.readline().strip()
            if line.startswith('WITNESS'):
                path.with_suffix('.witness').write_text(line+'\n')
                raise RuntimeError(line)
            values=list(map(int,line.split()))
            if len(values)!=8 or values[:3]!=[args.budget,k,i] or min(values)<0:raise RuntimeError(line)
            rows[str(i)]=values[3:]
            store(path,src)
        if proc.stdout.read() or proc.wait()!=0:raise RuntimeError('abnormal termination')
        src.update(exit=0,stopped=time.ctime())
        store(path,src)
    print(k,len(rows),*[sum(column) for column in zip(*rows.values())],flush=True)
