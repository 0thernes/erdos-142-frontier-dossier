"""Rebuild the signed strip theorem and its Lean dependencies. Python 3.10+ and elan."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / 'scale_windows'
VERSION = 'leanprover/lean4:v4.35.0'
BLOCK = re.compile(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|sorryAx)\b')
REPORT = re.compile(r"'([^']+)' depends on axioms: \[([^\]]+)\]")
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def require(condition, detail):
    if not condition:
        raise SystemExit(detail)


def main():
    for line in (HERE / 'SHA256SUMS').read_text('utf8').splitlines():
        digest, name = line.split('  ', 1)
        require(hashlib.sha256((HERE / name).read_bytes()).hexdigest() == digest, name)
    modules = {}
    def visit(name):
        if name in modules:
            return
        source = (HERE if name == 'Signed' else BASE) / (name + '.lean')
        code = source.read_text('utf8')
        require(not BLOCK.search(code), 'Review ' + name)
        for dep in re.findall(r'^import (\w+)$', code, re.M):
            if dep not in ('Std', 'Init'):
                visit(dep)
        modules[name] = source
    visit('Signed')
    reports = []
    with TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=tmp, ELAN_TOOLCHAIN=VERSION, LEAN_NUM_THREADS='1')
        lean = sp.check_output(['elan', 'which', 'lean'], env=env,
                               text=True).strip()
        # leanchecker launches lean again in the empty build directory.
        env.update(PATH=str(Path(lean).parent) + os.pathsep + env.get('PATH', ''))
        for name, source in modules.items():
            shutil.copyfile(source, Path(tmp) / source.name)
            run = sp.run([lean, '-j1', '-DwarningAsError=true', '-o', name+'.olean', source.name],
                         cwd=tmp, env=env, capture_output=True, encoding='utf8')
            require(run.returncode == 0, f'{name} failed ({run.returncode})\n'+run.stdout+run.stderr)
            require(not run.stderr.strip(), run.stderr)
            for line in run.stdout.splitlines():
                match = REPORT.fullmatch(line)
                require(match and set(match[2].split(', ')) <= ALLOWED, line)
            if name == 'Signed':
                reports = run.stdout.splitlines()
            print(name, 'compiled', flush=True)
        require(reports == (HERE / 'axioms.txt').read_text('utf8').splitlines(), 'Reports changed')
        checker = Path(lean).with_name('leanchecker' + Path(lean).suffix)
        sp.run([checker, *modules], cwd=tmp, env=env, check=True)
    print(f'Checked {len(modules)} modules and {len(reports)} signed theorem reports')


if __name__ == '__main__':
    main()
