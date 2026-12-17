"""Clean replay of the nine-term theorem. Python >= 3.10, elan and Lean 4.35.0."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import os
import re
import shutil
import subprocess as sp
import sys

ROOT = Path(__file__).resolve().parent
NEW = ('Count','NineCover','Double','Seven','Finish')
VERSION = 'leanprover/lean4:v4.35.0'
REPORT = re.compile(r"'([^']+)' depends on axioms: \[([^\]]+)\]")
BAD = re.compile(r'\b(sorry|sorryAx|admit|axiom|native_decide|implemented_by|unsafe)\b')

def require(ok, why):
    if not ok:
        raise RuntimeError(why)

def main():
    files = {}
    for line in (ROOT/'SHA256SUMS').read_text('utf8').splitlines():
        h, name = line.split('  ',1)
        require(name not in files and Path(name).name == name, name)
        require(hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==h,name)
        files[name] = h
    source = {name:ROOT/name for name in files}
    for line in (ROOT/'imports.txt').read_text('utf8').splitlines():
        h, name = line.split('  ',1)
        require(name not in source and Path(name).name == name and name.endswith('.lean'),name)
        folder = 'signed_slots' if name=='Signed.lean' else 'scale_windows'
        path = ROOT.parent/folder/name
        require(hashlib.sha256(path.read_bytes()).hexdigest()==h,name)
        source[name]=path
    mods = {}
    def visit(m):
        if m in mods:
            return
        name = m+'.lean'
        require(name in source,name)
        src = source[name].read_text('utf8')
        require(not BAD.search(src),name)
        for u in re.findall(r'^import (\w+)$',src,re.M):
            if u not in ('Std','Init'):
                visit(u)
        mods[m]=name
    visit('Finish')
    require(len(mods)==19 and all(m in mods for m in NEW), list(mods))
    expected = (ROOT/'axioms.txt').read_text('utf8').splitlines()
    results = []
    with TemporaryDirectory(dir=os.getenv('NINE_BUILD_ROOT')) as d:
        env = dict(os.environ,LEAN_PATH=d,ELAN_TOOLCHAIN=VERSION,LEAN_NUM_THREADS='1')
        lean = Path(sp.check_output(['elan','which','lean'],env=env,text=True).strip())
        env['PATH'] = str(lean.parent)+os.pathsep+env['PATH']
        version=sp.check_output([lean,'--version'],env=env,text=True).strip()
        require('version 4.35.0' in version,version)
        print(version,flush=True)
        for m, name in mods.items():
            shutil.copyfile(source[name],Path(d)/name)
            run=sp.run([lean,'-j1','-DwarningAsError=true','-o',m+'.olean',name],
                       env=env,cwd=d,capture_output=True,encoding='utf8')
            require(not run.returncode and not run.stderr.strip(),name+'\n'+run.stdout+run.stderr)
            for line in run.stdout.splitlines():
                mat=REPORT.fullmatch(line)
                require(mat and set(mat[2].split(', '))<={'propext','Classical.choice','Quot.sound'},line)
                if m in NEW:
                    results.append(line)
            print(m,'compiled',flush=True)
        require(sorted(results)==sorted(expected) and len(results)==12,results)
        require(any("Nine.nine'" in t for t in results),results)
        checker=lean.with_name('leanchecker'+lean.suffix)
        sp.run([checker,*mods],cwd=d,env=env,check=True)
    print('Kernel replay passed for all 19 modules. Checked 12 theorem reports.',flush=True)
    sp.run([sys.executable,'-B',str(ROOT/'test_seven.py')],check=True)

if __name__ == '__main__':
    main()
