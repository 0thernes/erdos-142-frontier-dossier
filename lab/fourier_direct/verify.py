"""Rebuild the six Fourier prerequisites and the five study modules from pinned sources."""
from pathlib import Path
import os, sys, hashlib, tempfile, argparse, subprocess, re, time
HERE = Path(__file__).resolve().parent
REV = '56a005855ea17e0b0958f73ec801ae140b0a1679'
BASE = 'Constants DominatingLaw CharacterAndOverlap LinearIndepToggle FourierExtraction MainBarrier'.split()
STUDY = ['MaskComparison','ExternalSlot','Rejection','Budget','Assembly']
NAMES = ['UnconditionalLasserre.'+x for x in 'wing_count masked_error masked_comparison masked_projected'.split()]
NAMES += ['FourierDirect.'+x for x in ('external_isometry external_bessel atom_bound mixture_bound level_bound sum_levels quarter_budget density_slack large_range greedy_range rejection_of_expansion').split()]
def require(ok,msg):
    if not ok:
        raise RuntimeError(msg)

def inputs(base):
    result = {'UnconditionalLasserre/'+n+'.lean':base/(n+'.lean') for n in BASE}
    for n in STUDY:
        result[n+'.lean'] = (HERE/'Comparison' if n=='MaskComparison' else HERE)/(n+'.lean')
    return result

def inventory(files):
    return ''.join(hashlib.sha256(f.read_bytes()).hexdigest()+'  '+name+'\n' for name,f in files.items())

def verify_reports(log):
    reports=[line for line in log.splitlines() if 'depends on axioms' in line]
    expected=["'"+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]" for name in NAMES]
    require(reports==expected,'Unexpected Lean dependency reports\n'+'\n'.join(reports))
    return '\n'.join(reports)+'\n'

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--base',type=Path,default=HERE.parent/'omni_unconditional_lasserre'/'UnconditionalLasserre')
    p.add_argument('--mathlib',type=Path,required=True)
    p.add_argument('--lean',default='lean')
    p.add_argument('--build',type=Path)
    args=p.parse_args()
    ml=args.mathlib.resolve()
    require(subprocess.check_output(['git','-C',str(ml),'rev-parse','HEAD']).decode().strip()==REV,'mathlib revision')
    files=inputs(args.base)
    require(inventory(files)==(HERE/'inputs.sha256').read_text(encoding='utf8'),'source hashes')
    with tempfile.TemporaryDirectory(dir=HERE) if not args.build else Directory(args.build) as tmp:
        root=Path(tmp).resolve()
        lib=ml/'.lake/build/lib/lean'
        env=dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[root,lib,*sorted((ml/'.lake/packages').glob('*/.lake/build/lib/lean'))])),
                 TEMP=str(root), TMP=str(root), TMPDIR=str(root), ELAN_TOOLCHAIN='leanprover/lean4:v4.35.0')
        version=subprocess.check_output([args.lean,'--version'],env=env,cwd=root).decode()
        require('version 4.35.0,' in version,version)
        print(version.strip(),flush=True)
        logs=[]
        for name,path in files.items():
            target=root/name
            target.parent.mkdir(exist_ok=True)
            data=path.read_bytes()
            # MainBarrier's introductory comment explicitly describes the absence
            # of placeholders. Keep the original bytes for hashing and compilation.
            scan=data
            if name=='UnconditionalLasserre/MainBarrier.lean':
                scan=data.replace(b'(zero `Expansion` hypothesis, zero `sorry`, zero custom axioms):',b'',1)
            require(not re.search(rb'\b(sorry|admit|native_decide|sorryAx|axiom)\b',scan),name)
            target.write_bytes(data)
            out=Path(name).with_suffix('.olean')
            cmd=[args.lean,'-j1','-DautoImplicit=false']
            if '/' not in name:cmd.append('-DwarningAsError=true')
            print('Building',name,flush=True)
            for pause in (0,8,20):
                time.sleep(pause)
                r=subprocess.run(cmd+['-o',str(out),name],cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
                log=r.stdout.decode('utf8')
                if not r.returncode or 'failed to read file' not in log:break
            if log:print(log,flush=True)
            require(not r.returncode and (root/out).is_file(),name)
            logs.append(log)
        require(inventory({n:root/n for n in files})==inventory(files),'input changed during build')
        report=verify_reports('\n'.join(logs))
        require(report==(HERE/'axioms.txt').read_text(encoding='utf8'),'axioms.txt differs')
        print('PASS: 11 sources, 15 dependency reports',flush=True)

class Directory:
    def __init__(self,p):self.path=p.resolve()
    def __enter__(self):
        self.path.mkdir(parents=True,exist_ok=False)
        return self.path
    def __exit__(self,*args):return False

if __name__=='__main__':main()
