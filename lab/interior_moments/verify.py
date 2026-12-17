"""Replay with Lean 4.35.0, Std and Python 3.10+."""
from pathlib import Path
import sys
import hashlib
import os
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
PARENTS = {
    'Triangle': ('triangle_criterion', 'd5a0a089a8e9074e62fd4e038f416f8056aef99b9d12b94dab41a9e03d17d9f5'),
    'Half': ('half_triangle', 'c26338803984d43174a131b38f61d5e6ea602b5371a8bbccef7b37d0185fda58'),
}
MODULES = ['Base', 'Forward', 'Converse', 'Interior']
NAMES = {'minimum', 'complement', 'upper', 'finiteForward',
         'uniform', 'densityStep', 'converse', 'criterion'}

def digest(data):
    return hashlib.sha256(data).hexdigest()

def main():
    if not __debug__:
        raise RuntimeError("Use Python without optimization.")
    lean = os.environ.get('LEAN_EXE', 'lean')
    version = subprocess.check_output([lean, '--version'], cwd=ROOT, encoding='utf8')
    assert 'version 4.35.0,' in version, version
    print(version.strip(), flush=True)
    spec = set()
    for row in (ROOT/'SHA256SUMS').read_text(encoding='utf8').splitlines():
        h, name = row.split('  ', 1)
        assert name == Path(name).name and name not in spec
        spec.add(name)
        assert h == digest((ROOT/name).read_bytes()), name
    assert {m+'.lean' for m in MODULES} | {'verify.py', 'finite.py', 'finite.tsv',
        'paper.pdf', 'paper.tex', 'README.md', 'lean-toolchain'} <= spec
    with tempfile.TemporaryDirectory(dir=ROOT) as td:
        tmp = Path(td)
        env = dict(os.environ, LEAN_PATH=td, LEAN_NUM_THREADS='2', TEMP=td, TMP=td)
        def build(name):
            return subprocess.run([lean, '-DwarningAsError=true', '-o', name+'.olean',
                name+'.lean'], cwd=tmp, env=env, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT, encoding='utf8')
        for m in [*PARENTS, *MODULES]:
            f = ROOT/(m+'.lean')
            if m in PARENTS and not f.exists():
                f = ROOT.parent/PARENTS[m][0]/f.name
            data = f.read_bytes().replace(b'\r\n', b'\n')
            if m in PARENTS:
                assert digest(data)==PARENTS[m][1], m
            else:
                assert not re.search(rb'\b(sorry|admit|axiom|unsafe|native_decide)\b',data), m
            (tmp/f.name).write_bytes(data)
            compiled = build(m)
            assert compiled.returncode == 0, compiled.stdout
            print('Compiled',m,flush=True)
        print(compiled.stdout.strip())
        rows = re.findall(r"'Interior\.(\w+)' depends on axioms: \[([^\]]+)\]", compiled.stdout)
        assert len(rows)==len(NAMES) and {n for n,_ in rows}==NAMES
        assert all(set(v.split(', ')) <= {'propext','Classical.choice','Quot.sound'} for _,v in rows)
        neg = 'import Interior\nexample : Interior.oddSum (fun _ => true) 2 = 3 := by rfl\n'
        (tmp/'Negative.lean').write_bytes(neg.encode())
        result = build('Negative')
        assert result.returncode != 0 and 'Negative.lean:2:' in result.stdout
        print('Rejected the false moment 3 for the two sites 0 and 1.',flush=True)
    subprocess.run([sys.executable,'-B',str(ROOT/'finite.py')],check=True)
    print('PASS')

if __name__=='__main__':
    main()
