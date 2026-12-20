"""Run disjoint eight-bit prefixes. Resume by validating all receipts and requesting missing masks."""
import argparse, hashlib, json, os, subprocess, time
from pathlib import Path
from replay import check_shard, checkpoint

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
if not 0<=args.worker<args.workers<=256 or not 0<=args.start<=args.stop<=args.budget<=15:raise ValueError(args)
exe=args.executable.resolve()
out=args.results.resolve()
out.mkdir(parents=True,exist_ok=True)
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def current_pins():return {p.name:digest(p) for p in (base/'cuts.cpp',base/'resume.cpp',exe)}
pins=current_pins()
if len(pins)!=3:raise ValueError('executable name collides with a source')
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
    keys=list(range(args.worker,256,args.workers))
    src=(checkpoint(path.read_text(encoding='utf8'),k,args.budget,pins,keys) if path.exists()
         else dict(pins=pins,k=k,budget=args.budget,rows={}))
    rows=src['rows']
    todo=[m for m in keys if str(m) not in rows]
    if not todo and src['exit'] is None:
        # A crash after the last mask left no successful exit to validate.
        # An empty invocation would not recheck any work.
        rows.clear()
        todo=keys
    if todo:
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
            check_shard(values[3:],k,i)
            rows[str(i)]=values[3:]
            store(path,src)
        tail=proc.stdout.read()
        if proc.wait()!=0 or tail:raise RuntimeError('abnormal termination')
        if current_pins()!=pins:raise ValueError('source or executable changed during replay')
        src.update(exit=0,stopped=time.ctime())
        store(path,src)
    print(k,len(rows),*[sum(column) for column in zip(*rows.values())],flush=True)
