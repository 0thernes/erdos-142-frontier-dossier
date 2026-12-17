"""Check rational dual weights without an LP solver. Optionally rebuild the Lean application."""
import argparse
from fractions import Fraction as Q
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PIN = '56a005855ea17e0b0958f73ec801ae140b0a1679'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def need(test, message):
    if not test:
        raise ValueError(message)


def verify(data):
    right = Q(1, 3)
    bounds = []
    count = 0
    for n, i, j, factor, rows in data:
        need(all(type(t) is int for t in (n, i, j)) and 0 < i <= j <= n, 'grid')
        need(Q(n-j, n) <= right < Q(i, n), 'uncovered ratio')
        coeff = [Q(0)]*(n+3)
        for tag, a, b, c, weight in rows:
            need(all(type(t) is int for t in (a, b, c)) and 0 <= a <= n and 0 <= b <= n, 'indices')
            need(isinstance(weight, str) and Q(weight) > 0, 'weight')
            w = Q(weight)
            if tag == 'p':
                need(b <= a and 2*a+b == c <= n, 'invalid gluing')
            else:
                need((tag, a+b, c) in [('x', i, n+1), ('y', j, n+2)], 'invalid cut')
                w = -w
            coeff[a] += w
            coeff[b] += w
            coeff[c] -= w
            count += 1
        need(min(coeff[1:n]) >= 0 and min(coeff[-2:]) >= 1, 'uncancelled terms')
        need(-coeff[n] == Q(factor) <= Q(43, 25), 'incorrect bound')
        bounds.append(Q(factor))
        right = Q(i, n)
    need(right >= Q(1, 2), 'missing balanced cuts')
    need(len(bounds) == 6 and count == 143 and max(bounds) == Q(43, 25), 'table mismatch')
    print(f'PASS | {len(bounds)} cells | {count} weighted rows | factor {max(bounds)}')


def run(args, cwd, env):
    p = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       text=True, encoding='utf8')
    if p.returncode:
        raise RuntimeError(f'{args[-1]} exit {p.returncode}\n{p.stdout}')
    return p.stdout


def replay(args):
    lib = args.mathlib.resolve()
    env = dict(os.environ, ELAN_TOOLCHAIN='leanprover/lean4:v4.35.0', GIT_OPTIONAL_LOCKS='0')
    need(run(['git', 'rev-parse', 'HEAD'], lib, env).strip() == PIN, 'Mathlib revision')
    need(not run(['git', 'status', '--porcelain', '--untracked-files=no'], lib, env), 'Mathlib edits')
    need('version 4.35.0,' in run([args.lean, '--version'], HERE, env), 'Lean version')
    print('Lean 4.35.0 | Mathlib', PIN, flush=True)
    expected = json.loads((HERE/'source-hashes.json').read_text(encoding='utf8'))
    modules = [(args.lab/'dyadic_splits', 'Extremal RampCriterion Cuts Sharp Curvature Envelopes Sampling Blocks Interval LogBudget Moment EverySplit Energy'),
               (args.lab/'three_part_splits', 'Gluing Three LogStep Charge Ratios BlockSeven SmallSide Pair Endpoint'),
               (HERE, 'MeshCut IntervalCut')]
    checked = {}
    with tempfile.TemporaryDirectory(prefix='rounded-') as work:
        tmp = Path(work).resolve()
        paths = [tmp] + [p/'.lake/build/lib/lean' for p in [lib, *sorted((lib/'.lake/packages').iterdir())]]
        env['LEAN_PATH'] = os.pathsep.join(str(p) for p in paths if p.is_dir())
        env['LEAN_SRC_PATH'] = str(tmp)
        for directory, names in modules:
            for name in names.split():
                file = name+'.lean'
                src = (directory/file).read_bytes().replace(b'\r\n', b'\n')
                checked[name] = hashlib.sha256(src).hexdigest()
                need(checked[name] == expected[name], 'changed source '+name)
                need(not re.search(rb'\b(sorry|admit|native_decide|unsafe|implemented_by|extern)\b|(?m:^\s*(?:(?:private|protected)\s+)?axiom\s)', src), 'proof escape '+name)
                (tmp/file).write_bytes(src)
                output = run([args.lean, '-j1', '-s65536', '-DwarningAsError=true', '-o', name+'.olean', file], tmp, env)
                deps = re.findall(r'depends on axioms:\s*\[([^\]]*)\]', output)
                reports = len(deps) + output.count('does not depend on any axioms')
                need(reports == src.count(b'#print axioms') and 'sorryAx' not in output, name)
                for dep in deps:
                    need(set(re.split(r',\s*', dep.strip())) <= ALLOWED, dep)
                print(name, checked[name], reports, flush=True)
                if directory == HERE:
                    print(output.strip())
    need(checked == expected and len(checked) == 24, 'missing source')
    print('PASS | 24 modules rebuilt')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lab', type=Path, default=HERE.parent)
    parser.add_argument('--mathlib', type=Path)
    parser.add_argument('--lean', default='lean')
    args = parser.parse_args()
    verify(json.loads((HERE/'cover43.json').read_text(encoding='utf8')))
    if args.mathlib:
        replay(args)
