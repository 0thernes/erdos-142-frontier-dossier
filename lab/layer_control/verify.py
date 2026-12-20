"""Python 3.10+, Lean 4.35.0 and Mathlib at the recorded revision."""
import hashlib,sys,subprocess,os,tempfile,shutil,re
from pathlib import Path
base=Path(__file__).resolve().parent
PIN='56a005855ea17e0b0958f73ec801ae140b0a1679'
def main():
    if not __debug__:raise RuntimeError("Run with assertions enabled.")
    wanted={'Control.lean','lean-toolchain','paper.tex','paper.pdf','finite.py','controls.json','verify.py','README.md','Statements.lean'}
    recorded={}
    for line in (base/'SHA256SUMS').read_text().splitlines():
        digest,name=line.split('  ',1)
        assert name in wanted and name not in recorded
        assert hashlib.sha256((base/name).read_bytes()).hexdigest()==digest,name
        recorded[name]=digest
    assert set(recorded)==wanted
    print('Source and paper checksums OK',flush=True)
    lean=os.environ.get('LEAN_EXE','lean')
    ver=subprocess.check_output([lean,'--version'],cwd=base,text=True)
    assert 'version 4.35.0,' in ver
    print(ver.strip())
    M=Path(os.environ['MATHLIB_DIR']).resolve()
    assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=M,text=True).strip()==PIN
    if subprocess.check_output(['git','--no-optional-locks','status','--porcelain','--untracked-files=no'],cwd=M):
        raise RuntimeError("Tracked Mathlib sources differ from the pin")
    paths=[M/'.lake/build/lib/lean']+[p/'.lake/build/lib/lean' for p in (M/'.lake/packages').iterdir() if p.is_dir()]
    assert (paths[0]/'Mathlib/Data/Finset/Powerset.olean').is_file()
    print('Mathlib revision',PIN,flush=True)
    with tempfile.TemporaryDirectory(dir=os.environ.get('TMP')) as tmp:
        temp=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[temp,*paths])),TMP=tmp,TEMP=tmp)
        for filename in ('Control.lean','lean-toolchain','Statements.lean'):
            shutil.copyfile(base/filename,temp/filename)
        def run(*args):
            return subprocess.run([lean,'-j2','-DwarningAsError=true',*args],cwd=temp,env=env,encoding='utf8',stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        r=run('-o','Control.olean','Control.lean')
        print(r.stdout,flush=True)
        assert r.returncode==0
        names={'oddBlock','evenBlock','incidence','compare','packing','secondMoment'}
        matches=re.findall(r"'LayerControl\.([\w]+)' depends on axioms: \[([^\]]+)\]",r.stdout)
        assert len(matches)==len(names) and set(m[0] for m in matches)==names
        without_choice = {'oddBlock', 'evenBlock'}
        for declaration, axioms in matches:
            expected = {'propext', 'Quot.sound'}
            if declaration not in without_choice:
                expected.add('Classical.choice')
            if set(axioms.split(', ')) != expected:
                raise RuntimeError('Unexpected dependencies for ' + declaration)
        statements = run('Statements.lean')
        print(statements.stdout, flush=True)
        statements.check_returncode()
        print('PASS both independent statement checks', flush=True)
        with (temp/'Negative.lean').open('w',encoding='utf8') as f:
            f.write('import Control\nopen LayerControl\nexample : ((Finset.range 3).image (fun i => 0+i*1)).card = 2 := by decide\n')
        c=run('Negative.lean')
        assert c.returncode!=0 and 'decide' in c.stdout and 'false' in c.stdout.lower(),c.stdout
        print('Rejected false claim of two distinct sites in the progression 0,1,2.',flush=True)
    subprocess.run([sys.executable,'-B',base/'finite.py'],check=True,cwd=base)
    print('PASS: confirmed six declarations and finite tests.')
if __name__=='__main__':main()
