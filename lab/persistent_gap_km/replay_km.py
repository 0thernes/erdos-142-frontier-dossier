"""Reproduce the three-term bound and the adjacent-gap theorem with Lean 4.35."""
import argparse
from concurrent.futures import ThreadPoolExecutor, FIRST_COMPLETED, wait
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import time
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
LIB_REV = '56a005855ea17e0b0958f73ec801ae140b0a1679'
TOOL = 'leanprover/lean4:v4.35.0'
REPOS = ['plby/lean-proofs', 'YaelDillies/apap', 'leanprover-community/add-combi']
FOUNDATIONS = {'propext', 'Classical.choice', 'Quot.sound'}
ENDPOINTS = {'KelleyBound': ['explicit_kelley'], 'Complete': ['Splice.sp35_complete', 'Adjacent.sp35_complete']}
UNSAFE = re.compile(r'\b(sorry|sorryAx|admit|native_decide|unsafe|axiom|implemented_by|'
                    r'extern|run_cmd|run_tac|elab|skipKernelTC|mkSorry|ofReduceBool|'
                    r'trustCompiler|reduceBool|evalExpr)\b')


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def git(repo, *args):
    return subprocess.check_output(['git', '-C', str(repo), *args]).decode().strip()


def path(name):
    check(re.fullmatch(r'[A-Za-z0-9_]+(\.[A-Za-z0-9_]+)*', name), 'Invalid module ' + name)
    return Path(*name.split('.')).with_suffix('.lean')


def fetch(url):
    for attempt in range(4):
        try:
            with urlopen(url, timeout=90) as response:
                return response.read()
        except OSError:
            if attempt == 3:
                raise
            time.sleep(2**attempt)


def adapt(name, text):
    if name == 'APAP.Prereqs.Convolution.Order':
        # Drop the unused positivity extension and its auxiliary import.
        text = text.split('namespace Mathlib.Meta.Positivity')[0]
        text = text.replace('import APAP.Prereqs.DummyPositivity\n', '').rstrip() + '\n'
    if name == 'ErdosProblems.Erdos140.Chang':
        text = text.replace('prod_le_prod (fun', 'prod_le_prod₀ (fun')
    if name == 'ErdosProblems.Erdos140.RelativeDissociation':
        text = text.replace('Finset.prod_le_one (fun', 'Finset.prod_le_one₀ (fun')
    return text


def prepare(work, gap, adjacent, offline, jobs):
    index = json.loads((HERE/'km_sources.json').read_bytes())
    revs = index['repositories']
    modules = index['modules']
    check(set(revs) == set(REPOS), 'Unexpected source repository')
    local = dict(zip(REPOS, offline or []))
    for repo, root in local.items():
        check(git(root, 'rev-parse', 'HEAD') == revs[repo], 'Wrong revision for ' + repo)
    check('APAP.Prereqs.DummyPositivity' not in modules, 'Unexpected tactic module')
    graph = {name: set(data['requires']) for name, data in modules.items()}

    def install(name):
        row = modules[name]
        repo, file = row['repo'], row['path']
        check(repo in REPOS and file in {path(name).as_posix(), 'src/latest/'+path(name).as_posix()},
              'Source path mismatch for ' + name)
        if local:
            data = (local[repo]/file).read_bytes()
        else:
            data = fetch(f'https://raw.githubusercontent.com/{repo}/{revs[repo]}/{file}')
        data = data.replace(b'\r\n', b'\n')
        check(sha256(data).hexdigest() == row['sha256'], 'Upstream hash mismatch for ' + name)
        content = adapt(name, data.decode('utf8')).encode('utf8')
        check(sha256(content).hexdigest() == row.get('built_sha256', row['sha256']),
              'Prepared hash mismatch for ' + name)
        dest = work/path(name)
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(content)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(install, modules))
    check(sha256(gap.read_bytes().replace(b'\r\n', b'\n')).hexdigest() == index['standalone'],
          'Unexpected PersistentGap source')
    for name, expected in index['adjacent'].items():
        data = (adjacent/path(name)).read_bytes().replace(b'\r\n', b'\n')
        check(sha256(data).hexdigest() == expected, 'Unexpected adjacent module ' + name)
        (work/path(name)).write_bytes(data)
        graph[name] = set(re.findall(r'^import (\w+)$', data.decode('utf8'), flags=re.MULTILINE)) & index['adjacent'].keys()
    for name, source, deps in [
        ('PersistentGap', gap, []),
        ('KelleyBound', HERE/'KelleyBound.lean', ['ErdosProblems.Erdos140']),
        ('AdjacentBridge', HERE/'AdjacentBridge.lean', ['Consequence', 'PersistentGap']),
        ('Complete', HERE/'Complete.lean', ['AdjacentBridge', 'PersistentGap', 'KelleyBound']),
    ]:
        (work/path(name)).write_bytes(source.read_bytes().replace(b'\r\n', b'\n'))
        graph[name] = set(deps)
    for name, deps in graph.items():
        text = (work/path(name)).read_text(encoding='utf8')
        check(not UNSAFE.search(re.sub(r'--[^\n]*', '', text)), 'Review source tokens in ' + name)
        check(deps <= graph.keys(), 'Unknown local dependency for ' + name)
    print(f'Prepared {len(modules)} pinned external modules, five interval modules and four local files', flush=True)
    return graph


def build(work, lib, graph, jobs):
    check(git(lib, 'rev-parse', 'HEAD') == LIB_REV, 'Wrong Mathlib revision')
    check(not git(lib, 'status', '--porcelain', '--untracked-files=no'), 'Modified Mathlib checkout')
    roots = [lib, *sorted((lib/'.lake/packages').iterdir())]
    search = [str(work)] + [str(d/'.lake/build/lib/lean') for d in roots if d.is_dir()]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(search), LEAN_NUM_THREADS='1',
               TMP=str(work), TEMP=str(work), TMPDIR=str(work))
    prefix = subprocess.check_output(['lean', '+'+TOOL, '--print-prefix'], env=env, text=True).strip()
    lean = Path(prefix)/'bin'/('lean.exe' if os.name == 'nt' else 'lean')
    logs = work/'logs'
    logs.mkdir()

    def compile_one(name):
        src = path(name)
        command = [str(lean), '-j1']
        if name in ENDPOINTS or name in {'Gap', 'Persistence', 'Selection', 'Endpoint', 'Consequence', 'AdjacentBridge', 'PersistentGap'}:
            command.append('-DwarningAsError=true')
        command.extend(['-o', str(src.with_suffix('.olean')), str(src)])
        result = subprocess.run(command, env=env, cwd=work, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        log = logs/(name+'.txt')
        log.write_bytes(result.stdout)
        out = result.stdout.decode('utf8', errors='replace')
        check(result.returncode == 0, f'Failed to compile {name}. See {log}\n' + out[-1200:])
        check('sorryAx' not in out and "uses 'sorry'" not in out, 'Incomplete proof in ' + name)
        if name in ENDPOINTS or name == 'PersistentGap':
            audited = []
            for line in out.splitlines():
                m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
                check(m and set(m[2].split(', ')) <= FOUNDATIONS, 'Unexpected output ' + line)
                audited.append(m[1])
            if name in ENDPOINTS:
                check(audited == ENDPOINTS[name], 'Missing audit for ' + name)
                print(out.rstrip(), flush=True)
            else:
                for theorem in ('Rankin.sp35', 'Splice.r_three_eq_rothNumberNat'):
                    check(theorem in audited, 'Missing audit for ' + theorem)

    done, running = set(), {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while len(done) != len(graph):
            for name, deps in graph.items():
                if len(running) >= jobs:
                    break
                if name not in done and name not in running and deps <= done:
                    running[name] = pool.submit(compile_one, name)
            check(running, 'Cyclic module graph')
            wait(running.values(), return_when=FIRST_COMPLETED)
            for name in list(running):
                if running[name].done():
                    running.pop(name).result()
                    done.add(name)
                    print(f'{len(done)}/{len(graph)} {name}', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--work', type=Path, required=True, help='new or empty working directory')
    parser.add_argument('--mathlib', type=Path, help='compiled Mathlib at ' + LIB_REV)
    parser.add_argument('--gap', type=Path, default=HERE.parent/'persistent_gap'/'PersistentGap.lean')
    parser.add_argument('--adjacent', type=Path, default=HERE.parent/'adjacent_persistence')
    parser.add_argument('--offline', type=Path, nargs=3, metavar=('LEAN_PROOFS', 'APAP', 'ADD_COMBI'))
    parser.add_argument('--jobs', type=int, default=2)
    parser.add_argument('--prepare-only', action='store_true', help='only stage and audit source files')
    args = parser.parse_args()
    check(args.prepare_only or args.mathlib, 'Pass --mathlib to replay Lean')
    check(args.jobs >= 1, 'Need one or more workers')
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    check(not any(work.iterdir()), 'Specify a new or empty directory')
    graph = prepare(work, args.gap, args.adjacent, args.offline, args.jobs)
    if args.prepare_only:
        print('Prepared sources only. No Lean verification was performed.')
    else:
        build(work, args.mathlib.resolve(), graph, args.jobs)
        print('Verified Splice.sp35_complete and Adjacent.sp35_complete using pinned external proofs.')
