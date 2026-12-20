"""Check the translated gaps imports and recompile the standard-library theorem file."""
from pathlib import Path
import argparse,hashlib,os,re,subprocess,tempfile
here=Path(__file__).resolve().parent
pin='f9b941ce66ac05a41e738d866e401f4ecfd8adb7'
files={'Gap':'b503e47394a48bc5e16928cfa367d8a6e9da228d','Window':'862d85ff70083b397d1faef9ff5871dc8d73a57f'}
parser=argparse.ArgumentParser()
parser.add_argument('--atlas',type=Path,help='Read the two pinned imports from the Atlas Git checkout instead of this package')
args=parser.parse_args()
def require(cond,msg):
    if not cond:raise ArithmeticError(msg)
with tempfile.TemporaryDirectory(dir=here) as work:
    env=dict(os.environ,LEAN_PATH=work,LEAN_NUM_THREADS='1')
    cmd=['lean','+leanprover/lean4:v4.35.0']
    version=subprocess.check_output(cmd+['--version'],cwd=work,env=env,text=True)
    print(version.strip(),flush=True)
    require('version 4.35.0,' in version,version)
    for name in [*files,'Corridor']:
        rel=name+'.lean'
        if name=='Corridor':
            raw=(here/rel).read_bytes()
        else:
            if args.atlas is None:
                raw=(here/rel).read_bytes()
            else:
                raw=subprocess.check_output(['git','--no-optional-locks','-C',args.atlas.resolve(),'show',pin+':lab/translated_gaps/'+rel])
            oid=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
            require(oid==files[name],oid)
        print(rel,hashlib.sha256(raw).hexdigest(),flush=True)
        require(not re.search(rb'\b(axiom|admit|sorry|native_decide|unsafe)\b',raw),rel)
        (Path(work)/rel).write_bytes(raw)
        run=subprocess.run(cmd+['-j1','-DwarningAsError=true','-o',name+'.olean',rel],env=env,cwd=work,
                            stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(run.stdout.decode('utf8','replace'),flush=True)
        run.check_returncode()
        if name=='Corridor':
            expected=re.findall(rb'^theorem (\w+)',raw,re.M)
            require(len(expected)>=9,expected)
            for thm in expected:
                rs=re.findall(rb"'Adjacent\.Corridor\."+thm+rb"' depends on axioms: \[([^]]+)\]",run.stdout)
                require(len(rs)==1 and set(rs[0].split(b', '))<={b'propext',b'Classical.choice',b'Quot.sound'},thm)
            print('PASS',len(expected),'corridor theorems with checked dependency reports')
