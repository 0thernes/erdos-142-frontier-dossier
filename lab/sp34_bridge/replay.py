"""Verify the original three Lean sources and the complete SP-34 comparison."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SOURCES = {
    'Doubling': ('uniform_doubling', '92416e535e025e67324c85c3cfecc4c611e80bf3a3913bfb47affc2dba6b4ef6'),
    'Envelope': ('five_thirds', 'ca9a23f51548e92049128f9e38bc2314c21d62c1084ee2442b73987f9b34ef72'),
    'IntervalGrowth': ('interval_growth', '565c92f604dab390e49de0a3ab1734c9be31c91628911436ba563869c8007220'),
    'Bridge': ('', '3c0af9d5f3612cd8b92301b5e3cc6c43ebe015958955b1f891720e0ebf3cef8c'),
}
EXPECTED = {
    'counts', 'predicateCounts', 'feasible', 'boolean_eq',
    'predicate_eq', 'agree', 'singleton', 'comparisons'
}
STANDARD = {'Classical.choice', 'choice', 'propext', 'Quot.sound'}


def main():
    with tempfile.TemporaryDirectory(prefix='sp34-') as tmp:
        work = Path(tmp)
        env = dict(os.environ, LEAN_PATH=tmp, ELAN_TOOLCHAIN='leanprover/lean4:v4.35.0')

        def run(*args):
            result = subprocess.run(args, cwd=work, env=env, encoding='utf8',
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode:
                raise SystemExit(result.stdout or f'Failed to execute {args}')
            return result.stdout

        version = run('lean', '--version')
        if not re.search(r'\bversion 4\.35\.0\b', version):
            raise SystemExit(version)
        print('Lean 4.35.0', flush=True)
        for mod, (directory, expected) in SOURCES.items():
            file = mod + '.lean'
            path = HERE.parent / directory / file if directory else HERE / file
            if not path.exists():
                path = HERE / file
            data = path.read_bytes()
            if hashlib.sha256(data).hexdigest() != expected:
                raise SystemExit(f'Unexpected SHA-256 for {path}')
            (work / file).write_bytes(data)
            output = run('lean', '-j1', '-DwarningAsError=true', '-o', mod + '.olean', file)
            rows = re.findall(r"^'([^']+)' depends on axioms: \[(.*?)\]$", output, re.M)
            if not rows or any(set(ax.split(', ')) - STANDARD for _, ax in rows):
                raise SystemExit(output or f'Missing dependency report for {file}')
            print(f'{file} SHA-256 {expected}, {len(rows)} dependency reports', flush=True)
            if mod == 'Bridge':
                if len(rows) != len(EXPECTED) or {n for n, _ in rows} != {'SP34.' + n for n in EXPECTED}:
                    raise SystemExit('Unexpected bridge declarations')
                print(output.rstrip(), flush=True)
        run('leanchecker', *SOURCES)
        print('PASS leanchecker Doubling Envelope IntervalGrowth Bridge')


if __name__ == '__main__':
    main()
