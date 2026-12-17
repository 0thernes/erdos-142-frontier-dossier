"""Rebuild the finite checks, all Lean dependencies and the two extension modules."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PIN = '56a005855ea17e0b0958f73ec801ae140b0a1679'
TOOL = 'leanprover/lean4:v4.35.0'
ORDER = ('Growth Blocks ShortBlocks ShortSum ShortPrefix GapFamily Obstruction '
         'Attain Seed ShortDefect ShortLimit TailNat ShortSphere ExactLimit After').split()


def run(cmd, cwd, env):
    job = subprocess.run(cmd, cwd=cwd, env=env, encoding='utf8',
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if job.returncode:
        raise RuntimeError(f'{cmd} failed ({job.returncode})\n{job.stdout}')
    return job.stdout


def check(condition, msg):
    if not condition:
        raise ValueError(msg)


def rebuild(lib, lab, temp):
    env = dict(os.environ, ELAN_TOOLCHAIN=TOOL, LEAN_NUM_THREADS='1',
               PYTHONUTF8='1', PYTHONDONTWRITEBYTECODE='1',
               TEMP=str(temp), TMPDIR=str(temp), TMP=str(temp))
    check(run(['git','rev-parse','HEAD'],lib,env).strip()==PIN, 'Mathlib revision')
    check(not run(['git','--no-optional-locks','status','--porcelain','-uno'],lib,env), 'Dirty Mathlib')
    check(run([sys.executable,'-B','check.py'],HERE,env)==(HERE/'finite.txt').read_text(encoding='utf8'),
          'Finite control output differs')
    lean = Path(run(['elan','which','lean'], HERE, env).strip())
    checker = lean.with_name('leanchecker'+lean.suffix)
    check('version 4.35.0,' in run([lean,'--version'],temp,env), 'Lean version')
    libs = [p/'.lake/build/lib/lean' for p in [lib,*sorted((lib/'.lake/packages').iterdir())]]
    env['LEAN_PATH']=os.pathsep.join([str(temp),*(str(p) for p in libs if p.is_dir())])
    lines = (HERE/'verification.txt').read_text(encoding='utf8').splitlines()
    check(lines[1]==PIN and 'version 4.35.0,' in lines[0], 'Receipt header')
    rows = []
    for name in ORDER:
        src = name+'.lean'
        folder = (HERE if name in ('Seed','After') else
                  lab/'uniform_prefix' if name in ('Obstruction','Attain') else lab/'short_blocks')
        raw = (folder/src).read_bytes()
        digest = hashlib.sha256(raw).hexdigest()+'  '+src
        check(digest in lines, 'Hash mismatch in '+src)
        check(not re.search(rb'\b(sorry|admit|axiom|native_decide|unsafe)\b',raw), src)
        (temp/src).write_bytes(raw)
        out = run([lean,'-j1','-DwarningAsError=true','-o',name+'.olean',src],temp,env)
        reports = [x for x in out.splitlines() if x.strip()]
        check(len(reports)==raw.count(b'#print axioms'), out)
        for line in reports:
            m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)",line)
            check(m and (not m[2] or set(m[2].split(', ')) <= {'Classical.choice','propext','Quot.sound'}),line)
        check('sorryAx' not in run([checker,name],temp,env),name)
        rows.extend([digest,*reports])
        print(name,'passed', flush=True)
    check(rows==lines[2:], 'Source or axiom report differs')
    print('Finite checks, 15 module builds and kernel replays passed.')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mathlib',type=Path,required=True)
    parser.add_argument('--lab',type=Path,default=HERE.parent)
    args=parser.parse_args()
    check(__debug__ and sys.version_info >= (3,10),'Use Python 3.10+ without optimization')
    with tempfile.TemporaryDirectory() as work:
        rebuild(args.mathlib.resolve(),args.lab.resolve(),Path(work))
