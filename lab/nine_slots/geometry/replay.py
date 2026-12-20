"""Rebuild the checked components of the blocking construction."""
from pathlib import Path
import hashlib
import os
import shutil
import subprocess as sp
import sys
import tempfile

ROOT=Path(__file__).resolve().parent

def require(ok, why):
    if not ok:
        raise RuntimeError(why)

def main():
    files=set()
    for row in (ROOT/'SHA256SUMS').read_text('utf8').splitlines():
        h,name=row.split('  ',1)
        require(name==Path(name).name and name not in files,name)
        require(hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==h,name)
        files.add(name)
    require(files=={'Geometry.lean','Geometry.tex','Geometry.pdf','check.py','README.md',
                    'axioms.txt','replay.py','lean-toolchain'},files)
    require((ROOT/'lean-toolchain').read_text('utf8').strip()=='leanprover/lean4:v4.35.0','wrong toolchain')
    expected=(ROOT/'axioms.txt').read_text('utf8').splitlines()
    names='noLine absent tagPairs floorExact moment separate cost pivot'.split()
    require(len(expected)==len(names),'incomplete declaration report')
    for name,line in zip(names,expected):
        prefix="'NineGeometry."+name+"' "
        require(line.startswith(prefix),line)
        detail=line[len(prefix):]
        direct=detail=='does not depend on any axioms'
        lead='depends on axioms: ['
        require(direct or (detail.startswith(lead) and detail.endswith(']') and
                set(detail[len(lead):-1].split(', ')) <= {'propext','Quot.sound','Classical.choice'}),line)
    with tempfile.TemporaryDirectory(dir=os.getenv('NINE_BUILD_ROOT')) as d:
        env=dict(os.environ,ELAN_TOOLCHAIN='leanprover/lean4:v4.35.0',LEAN_NUM_THREADS='1',LEAN_PATH=d)
        lean=Path(sp.check_output(['elan','which','lean'],env=env,text=True).strip())
        env['PATH']=str(lean.parent)+os.pathsep+env['PATH']
        shutil.copyfile(ROOT/'Geometry.lean',Path(d)/'Geometry.lean')
        run=sp.run([lean,'-j1','-DwarningAsError=true','-o','Geometry.olean','Geometry.lean'],
                   cwd=d,env=env,capture_output=True,encoding='utf8')
        require(run.returncode==0 and not run.stderr.strip(),run.stdout+run.stderr)
        require(run.stdout.splitlines()==expected,run.stdout)
        print(run.stdout,flush=True)
        sp.run([lean.with_name('leanchecker'+lean.suffix),'Geometry'],cwd=d,env=env,check=True)
    print('Geometry kernel replay passed',flush=True)
    sp.run([sys.executable,'-B',str(ROOT/'check.py')],check=True)

if __name__=='__main__':
    main()
