"""Compile the Lean source with an installed, pinned Mathlib checkout."""
from pathlib import Path
from subprocess import run,check_output
import argparse, os, sys, shutil, hashlib, tempfile
here=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument('--mathlib',type=Path,default=here.parent.parent/'05_BoundedDiff_and_Topics_17_to_28/05_Topics25_to_28/p28/lib')
parser.add_argument('--lean-bin',type=Path,default=Path.home()/'.elan/toolchains/leanprover--lean4---v4.35.0/bin')
parser.add_argument('--file',default='Cyclic.lean')
parser.add_argument('--check',action='store_true')
args=parser.parse_args()
lib=args.mathlib.resolve()
sys.stdout.reconfigure(encoding='utf8',line_buffering=True)
pin=check_output(['git','-C',lib,'rev-parse','HEAD'],text=True).strip()
if pin!='56a005855ea17e0b0958f73ec801ae140b0a1679':
 raise ValueError('Mathlib rev differs from the study pin')
print('Mathlib', pin)
root=lib/'.lake'
paths=[root/'build/lib/lean']+[p/'.lake/build/lib/lean' for p in sorted((root/'packages').iterdir()) if p.is_dir()]
src=here/args.file
print(src.name,hashlib.sha256(src.read_bytes()).hexdigest())
with tempfile.TemporaryDirectory(dir=here) as tmp:
 env=dict(os.environ,PATH=str(args.lean_bin.resolve())+os.pathsep+os.environ["PATH"],LEAN_PATH=os.pathsep.join([tmp]+list(map(str,paths))),TMP=tmp,TEMP=tmp,TMPDIR=tmp)
 def execute(*cmd,cwd=here):
  p=run([str(args.lean_bin.resolve()/(cmd[0]+('.exe' if os.name=='nt' else ''))),*cmd[1:]],cwd=cwd,env=env,capture_output=True,encoding='utf8',errors='replace')
  print(p.stdout,p.stderr,sep='')
  if cmd==('lean','--version') and 'version 4.35.0,' not in p.stdout:
   raise ValueError('Expected Lean 4.35.0')
  if p.returncode or 'sorryAx' in p.stdout:raise SystemExit(p.returncode or 1)
 execute('lean','--version')
 if src.name=='Wrapped.lean':
  atlas=here.parent.parent.parent/'01_Canonical_Repos/erdos-142-atlas'
  crossing=(here/'Crossing.lean').read_bytes() if (here/'Crossing.lean').exists() else check_output(['git','-C',atlas,'show','db1d1de4:lab/entropy_e1/Crossing.lean'])
  if hashlib.sha256(crossing).hexdigest()!='7404da87a11ddf913b9a115c7f6f7b48e8e9ac677b09a3c528c78e5ff5a1d6b7':
   raise ValueError('Crossing.lean differs from the study pin')
  print('Crossing.lean',hashlib.sha256(crossing).hexdigest())
  (Path(tmp)/'Crossing.lean').write_bytes(crossing)
  execute('lean','-j1','-DwarningAsError=true','-o','Crossing.olean','Crossing.lean',cwd=tmp)
  if args.check:execute('leanchecker','Crossing',cwd=tmp)
 execute('lean','-j1','-DwarningAsError=true','-o',str(Path(tmp)/(src.stem+'.olean')),src.name)
 if args.check:execute('leanchecker',src.stem)
 print('PASS',src.name,'including leanchecker' if args.check else 'compiler only')
