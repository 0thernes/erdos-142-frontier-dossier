"""Rebuild in isolation. Python 3.10+ and Lean v4.35.0 with Std."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
BASE = 'd5a0a089a8e9074e62fd4e038f416f8056aef99b9d12b94dab41a9e03d17d9f5'
NAMES = {'lag', 'inverse', 'bestUpper', 'finite', 'grows', 'criterion'}


def check(ok, explanation):
    if not ok:
        raise ValueError(explanation)


def main():
    check(__debug__, 'run Python without optimization')
    base = Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else HERE.parent/'triangle_criterion/Triangle.lean'
    if len(sys.argv) == 1 and (HERE/'Triangle.lean').exists():
        base = HERE/'Triangle.lean'
    lean = os.getenv('LEAN_EXE', 'lean')
    version = subprocess.check_output([lean, '--version'], cwd=HERE, encoding='utf8')
    check('version 4.35.0,' in version, version)
    print(version.strip(), flush=True)
    names = set()
    for row in (HERE/'SHA256SUMS').read_text(encoding='utf8').splitlines():
        digest, name = row.split('  ', 1)
        check(name == Path(name).name and name not in names, name)
        names.add(name)
        check(hashlib.sha256((HERE/name).read_bytes()).hexdigest() == digest, name)
    check({'Half.lean','finite.py','finite.tsv','verify.py','paper.tex','paper.pdf',
           'lean-toolchain','README.md'} <= names, 'incomplete manifest')
    src = base.read_bytes().replace(b'\r\n', b'\n')
    check(hashlib.sha256(src).hexdigest() == BASE, 'wrong Triangle.lean')
    print('Package hashes and the parent study match.', flush=True)
    with tempfile.TemporaryDirectory(dir=HERE) as t:
        tmp = Path(t)
        (tmp/'Triangle.lean').write_bytes(src)
        code = (HERE/'Half.lean').read_text(encoding='utf8')
        check(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', code), 'untrusted shortcut')
        (tmp/'Half.lean').write_text(code, encoding='utf8')
        env = dict(os.environ, LEAN_PATH=t, LEAN_NUM_THREADS='2')
        def compile_lean(module):
            return subprocess.run([lean, '-DwarningAsError=true', '-o', module+'.olean', module+'.lean'],
                                  cwd=tmp, env=env, encoding='utf8',
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        for module in ['Triangle','Half']:
            build = compile_lean(module)
            check(build.returncode == 0, build.stdout)
            print(build.stdout.strip(), flush=True)
        rows = re.findall(r"'Half\.(\w+)' depends on axioms: \[([^\]]+)\]",build.stdout)
        check({n for n,_ in rows} == NAMES, 'missing dependency report')
        for name, deps in rows:
            check(set(deps.split(', ')) <= {'propext','Classical.choice','Quot.sound'},name)
        (tmp/'Negative.lean').write_text('import Half\nexample : (0:Nat) = 1 := by rfl\n',encoding='utf8')
        neg = compile_lean('Negative')
        check(neg.returncode != 0 and 'Negative.lean:2:' in neg.stdout, 'unexpected negative control')
        print('False equality rejected at line 2.',flush=True)
    subprocess.run([sys.executable, '-B', 'finite.py'], cwd=HERE, check=True)
    print('PASS')

if __name__ == '__main__':
    main()
