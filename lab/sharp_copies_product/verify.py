"""Verify the signed product and exact-layer proof from source with a pinned Mathlib cache."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
REV = '56a005855ea17e0b0958f73ec801ae140b0a1679'
CORE = 'Kernel Homogeneous Shift Weights Gram Transfer'.split()
PRODUCT = 'CopyDefs CopySplit CopyPSD CopyPair CopyOrth CopyEnergy CopyPush CopyTransfer'.split()
NAMES = CORE + ['SharpCopies'] + PRODUCT


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def inputs(lab):
    return {n: (lab / 'exact_cardinality' if n in CORE else
                lab / 'sharp_copies' if n == 'SharpCopies' else HERE) / (n + '.lean')
            for n in NAMES}


def inventory(paths):
    return ''.join(f'{sha256(f.read_bytes()).hexdigest()}  {name}.lean\n'
                   for name, f in paths.items())


def validate(reports):
    found = []
    for row in reports.splitlines():
        m = re.fullmatch(r"'([\w.]+)' depends on axioms: \[([^]]+)\]", row)
        check(m, row)
        check(set(m[2].split(', ')) <= {'propext', 'Classical.choice', 'Quot.sound'}, row)
        found.append(m[1])
    check(len(set(found)) == len(found) == 42, 'Expected exactly 42 distinct declarations')
    check(sum(n.startswith('CopyProduct.') for n in found) == 11, 'Missing product results')
    check({'CopyProduct.product_layer', 'CopyProduct.product_localized',
           'ExactLayer.transfer', 'SharpCopies.quarter'} <= set(found), 'Missing endpoints')


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--mathlib', type=Path, required=True, help='Built Mathlib checkout')
    ap.add_argument('--lab', type=Path, default=HERE.parent, help='Directory of companion studies')
    ap.add_argument('--lean', default='lean', help='Lean 4.35.0 executable')
    args = ap.parse_args()
    sources = inputs(args.lab.resolve())
    expected = (HERE / 'axioms.txt').read_text(encoding='utf-8')
    validate(expected)
    check(inventory(sources) == (HERE / 'inputs.sha256').read_text(encoding='utf-8'),
          'Source inventory differs from the checked proof')
    ml = args.mathlib.resolve()
    head = subprocess.check_output(['git', '-C', ml, 'rev-parse', 'HEAD'], text=True).strip()
    check(head == REV, 'Wrong Mathlib revision')
    libs = [ml / '.lake/build/lib/lean', *sorted((ml / '.lake/packages').glob('*/.lake/build/lib/lean'))]
    check((libs[0] / 'Mathlib/Analysis/Matrix/Order.olean').is_file(), 'Build or cache Matrix.Order first')
    version = subprocess.check_output([args.lean, '--version'], encoding='utf-8')
    check('version 4.35.0,' in version, version)
    reports = []
    with tempfile.TemporaryDirectory(prefix='signed-product-') as directory:
        work = Path(directory)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [work, *libs])))
        for n, src in sources.items():
            print(f'Checking {n}', flush=True)
            f = work / src.name
            f.write_bytes(src.read_bytes())
            cmd = [args.lean, '-j1', '-DwarningAsError=true', '-o', n + '.olean', f.name]
            proc = subprocess.run(cmd, cwd=work, env=env, encoding='utf-8',
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            check(proc.returncode == 0, f'{n} failed\n{proc.stdout}')
            reports.append(proc.stdout)
        check(inventory({n: work / f.name for n, f in sources.items()}) ==
              (HERE / 'inputs.sha256').read_text(encoding='utf-8'), 'An input changed during replay')
    result = ''.join(reports)
    validate(result)
    check(result == expected, 'Unexpected dependency report\n' + result)
    print('PASS: 15 modules, 42 dependency reports, 11 declarations in CopyProduct.')


if __name__ == '__main__':
    main()
