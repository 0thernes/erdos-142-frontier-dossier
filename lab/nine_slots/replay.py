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

REQUIRED = {name+'.lean' for name in NEW} | {
    'README.md','Nine.tex','Nine.pdf','replay.py','test_seven.py',
    'lean-toolchain','axioms.txt','imports.txt','test_integrity.py',
}

def verify_sources():
    # Requiring the input list separately prevents omissions from passing silently.
    files = {}
    for line in (ROOT/'SHA256SUMS').read_text('utf8').splitlines():
        h, name = line.split('  ',1)
        require(name not in files and Path(name).name == name, name)
        require(hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==h,name)
        files[name] = h
    require(set(files)==REQUIRED, 'manifest mismatch: '+str(sorted(REQUIRED ^ set(files))))
    require((ROOT/'lean-toolchain').read_text('utf8').strip()==VERSION,'wrong toolchain')
    paper = ' '.join((ROOT/'Nine.tex').read_text('utf8').split())
    require('hypothesis is false' in paper and 'hypothesis in that application is unresolved' not in paper
            and 'gap to $7/12$' in paper, 'paper no longer records the obstruction and open endpoint')
    source = {name:ROOT/name for name in files}
    for line in (ROOT/'imports.txt').read_text('utf8').splitlines():
        h, name = line.split('  ',1)
        require(name not in source and Path(name).name == name and name.endswith('.lean'),name)
        folder = 'signed_slots' if name=='Signed.lean' else 'scale_windows'
        path = ROOT.parent/folder/name
        require(hashlib.sha256(path.read_bytes()).hexdigest()==h,name)
        source[name]=path
    require(len(source)==len(files)+14, 'expected fourteen imported Lean files')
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
    require(set(mods.values())=={name for name in source if name.endswith('.lean')},
            'unreachable Lean files in manifest')
    return source,mods

def main():
    source,mods=verify_sources()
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
        require(sorted(results)==sorted(expected) and len(results)==13,results)
        for name in ('nine','middleExact'):
            require(any(t.startswith("'SlotBound.Lift.Nine."+name+"' depends on axioms: ")
                        for t in results), 'missing declaration '+name)
        checker=lean.with_name('leanchecker'+lean.suffix)
        sp.run([checker,*mods],cwd=d,env=env,check=True)
    print('Kernel replay passed for all 19 modules. Checked 13 theorem reports.',flush=True)
    sp.run([sys.executable,'-B',str(ROOT/'test_seven.py')],check=True)

if __name__ == '__main__':
    main()
