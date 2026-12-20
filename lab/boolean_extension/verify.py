"""Replay the table transfer with prebuilt imports, or with a fresh rebuild of all imports."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess as sp
import tempfile

here = Path(__file__).resolve().parent

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--lean', default='lean')
parser.add_argument('--mathlib', type=Path, required=True)
parser.add_argument('--cache', type=Path, help='Directory containing the 15 compiled local dependencies')
parser.add_argument('--lab', type=Path, default=here.parent)
args = parser.parse_args()
ml = args.mathlib.resolve()
lab = args.lab.resolve()
if sp.check_output(['git', '-C', ml, 'rev-parse', 'HEAD'], text=True).strip() != '56a005855ea17e0b0958f73ec801ae140b0a1679':
    raise ValueError('Wrong Mathlib revision')
if 'version 4.35.0,' not in sp.check_output([args.lean, '--version'], env=dict(os.environ, ELAN_TOOLCHAIN='leanprover/lean4:v4.35.0'), text=True):
    raise ValueError('Use Lean 4.35.0')
libs = [ml/'.lake/build/lib/lean', *sorted((ml/'.lake/packages').glob('*/.lake/build/lib/lean'))]
if args.cache:
    libs.insert(0, args.cache.resolve())
names = ['inversion','mass','cardinality','support','coordinates','quadratic',
         'positive_of_moments','positive','shifted_inversion','table_localized','interval_table','table_layer']
expected = [f"'BooleanExtension.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in names]
with tempfile.TemporaryDirectory(dir=here) as tmp:
    work = Path(tmp)
    env = dict(os.environ, ELAN_TOOLCHAIN='leanprover/lean4:v4.35.0', TEMP=tmp, TMP=tmp, TMPDIR=tmp, LEAN_PATH=os.pathsep.join(map(str,[work,*libs])))
    entries = (lab/'sharp_copies_product/inputs.sha256').read_text().splitlines()
    if len(entries) != 15 or len({row.split()[-1] for row in entries}) != 15:
        raise ValueError('Expected 15 dependencies')
    files = []
    for row in entries:
        sha, name = row.split()
        if not re.fullmatch(r'[A-Za-z]+\.lean',name):
            raise ValueError(name)
        sub = 'sharp_copies_product' if name.startswith('Copy') else 'sharp_copies' if name == 'SharpCopies.lean' else 'exact_cardinality'
        data = (lab/sub/name).read_bytes()
        if hashlib.sha256(data).hexdigest() != sha:
            raise ValueError('Input hash mismatch: '+name)
        if not args.cache:
            (work/name).write_bytes(data)
            files.append(name)
    main = 'BooleanExtension.lean'
    (work/main).write_bytes((here/main).read_bytes())
    for name in files+[main]:
        res = sp.run([args.lean, '-j1', '-DwarningAsError=true', '-o', name[:-5]+'.olean', name], cwd=work,
                     env=env, stdout=sp.PIPE, stderr=sp.STDOUT, encoding='utf8')
        if res.returncode or not (work/(name[:-5]+'.olean')).is_file():
            raise RuntimeError(res.stdout)
    if res.stdout.splitlines() != expected or expected != (here/'axioms.txt').read_text(encoding='utf8').splitlines():
        raise ValueError(res.stdout)
    print(res.stdout, end='')
    print('PASS. Twelve standard-axiom reports. Rebuilt modules:', len(files)+1)
