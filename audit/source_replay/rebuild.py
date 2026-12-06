from argparse import ArgumentParser
from collections import Counter, defaultdict
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import heapq
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from time import monotonic, time

from inputs import digest

TOOLING = Path(__file__).resolve().parent
WORKTREE = TOOLING.parents[1]
PROOF = WORKTREE / 'oppermann-p2'
STATEMENT_AUDIT = WORKTREE / 'audit' / 'FourRegimes.lean'
COUNT_AUDIT = TOOLING / 'AuditCounts.lean'
CORE = {'Init', 'Lean', 'Std', 'Lake'}
PACKAGE_ARGS = {
    'mathlib': ('-Dpp.unicode.fun=true', '-DautoImplicit=false', '-DmaxSynthPendingDepth=3',
                '-Dweak.linter.unreachableTactic=false', '-Dweak.linter.unnecessarySeqFocus=false',
                '-Dweak.linter.mathlibStandardSet=true', '-Dweak.linter.style.header=true',
                '-Dweak.linter.checkInitImports=true', '-Dweak.linter.allScriptsDocumented=true',
                '-Dweak.linter.style.longFile=1500'),
    'batteries': ('-Dlinter.missingDocs=true',),
    'Cli': ('-Dexperimental.module=true',),
}
PROOF_ARGS = {
    'Lib': ('--tstack=400000', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
            '-DmaxSynthPendingDepth=3', '-Dpp.unicode.fun=true', '-DmaxHeartbeats=4000000'),
    'SchoenfeldRH': ('-DautoImplicit=false',),
    'PrimeNumberTheoremAnd': ('-Dpp.unicode.fun=true', '-Dpp.proofs.withType=false',
            '-DautoImplicit=false', '-DrelaxedAutoImplicit=false', '-Dwarn.sorry=false',
            '-Dlinter.mathlibStandardSet=true', '-Dlinter.style.header=false',
            '-Dlinter.style.openClassical=false', '-Dlinter.style.longLine=false',
            '-Dlinter.style.emptyLine=false', '-Dlinter.flexible=true'),
}
for _root in ('New', 'Main', 'Statements'):
    PROOF_ARGS[_root] = PROOF_ARGS['Lib']
TARGET = 'OppermannP2.Analytic.FourRegimeTarget'
TARGET_DECLARATION = 'OppermannP2.oppermann_p2_four_regimes'
# These modules required isolated jobs in the macOS source replay.
ISOLATED_MEMORY = {
    'OppermannP2.HalfTableFirstD9': 24576,
    'OppermannP2.HalfTableHighD3Stages.HighQuarterSeed': 15500,
    'OppermannP2.Analytic.D8Pilot1968Numbers': 24576,
}



def save(path, value):
    pending = path.with_suffix('.tmp')
    pending.write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n')
    pending.replace(path)


def output_for(lib, name):
    return lib.joinpath(*name.split('.')).with_suffix('.olean')


def main():
    parser = ArgumentParser(description='Rebuild every non-toolchain module in the source import closure.')
    parser.add_argument('--run-dir', required=True, type=Path)
    parser.add_argument('--lean', required=True, type=Path)
    parser.add_argument('--jobs', type=int, default=6)
    parser.add_argument('--memory', type=int, default=15500)
    parser.add_argument('--proof-jobs', type=int, default=2)
    parser.add_argument('--resume', action='store_true')
    args = parser.parse_args()
    if min(args.jobs, args.proof_jobs, args.memory) < 1:
        parser.error('jobs, proof-jobs and memory must be positive')
    run = args.run_dir.resolve()
    lean = str(args.lean.resolve())
    mixed_job_limit = max(4, args.proof_jobs)
    plan_file = run / 'plan.jsonl'
    plan = {row['name']: row for row in map(json.loads, plan_file.open())}
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    if 'version 4.35.0,' not in version:
        raise RuntimeError(f'The release pins Lean 4.35.0, got {version}')
    provenance = {
        'target': TARGET,
        'plan_sha256': digest(plan_file),
        'lean': version,
        'package_sources_sha256': digest(run / 'package-provenance.json'),
        'audit_sha256': digest(STATEMENT_AUDIT),
        'count_audit_sha256': digest(COUNT_AUDIT),
        'initial_lean_path': [str(run / 'lib')],
        'fresh_library_initial_contents': 0,
    }
    provenance['input_provenance_sha256'] = digest(run / 'input-provenance.json')
    deps = {name: {imp for imp in row['imports'] if imp.split('.')[0] not in CORE}
            for name, row in plan.items()}
    missing = {imp for inputs in deps.values() for imp in inputs if imp not in plan}
    if missing:
        raise RuntimeError(f'Unresolved source dependencies: {sorted(missing)}')
    if TARGET not in plan:
        raise RuntimeError(f'Missing target {TARGET}')
    from graphlib import TopologicalSorter
    order = list(TopologicalSorter(deps).static_order())
    reverse = defaultdict(list)
    for name, parents in deps.items():
        for parent in parents:
            reverse[parent].append(name)
    is_package = {name: (run / 'packages') in Path(row['source']).parents for name, row in plan.items()}
    rank = {}
    for name in reversed(order):
        rank[name] = 1 + max((rank[dependent] for dependent in reverse[name]), default=0)

    lib, logs = run / 'lib', run / 'logs'
    history = run / 'compiled.jsonl'
    metadata = run / 'build-provenance.json'
    done = set()
    if args.resume:
        if not metadata.is_file() or json.loads(metadata.read_text()) != provenance:
            raise RuntimeError('Cannot resume with different plan, package, compiler or audit provenance')
        if not lib.is_dir() or not logs.is_dir():
            raise RuntimeError('Resume requires the existing build directories')
        latest = {}
        if history.exists():
            for line in history.open():
                record = json.loads(line)
                latest[record['name']] = record
        for name, record in latest.items():
            if record['returncode'] == 0 and output_for(lib, name).is_file():
                if record['source_sha256'] != digest(Path(plan[name]['source'])):
                    raise RuntimeError(f'Compiled input source changed at {name}')
                done.add(name)
        for name in done:
            if not deps[name] <= done:
                raise RuntimeError(f'Resume artifacts are not dependency-closed at {name}')
    else:
        if any(path.exists() for path in (lib, logs, history, metadata)):
            raise RuntimeError('A fresh run requires a new output library and build history')
        lib.mkdir()
        logs.mkdir()
        save(metadata, provenance)
    env = {k: v for k, v in os.environ.items() if k not in ('LEAN_PATH', 'LEAN_SYSROOT', 'LEAN_SRC_PATH')}
    env.update(LEAN_PATH=str(lib), LEAN_NUM_THREADS='1')
    start = monotonic()
    failures = {}
    group_done = Counter('package' if is_package[n] else 'proof' for n in done)
    togo = {name: len(parents - done) for name, parents in deps.items() if name not in done}
    ready = [(-rank[name], name) for name, count in togo.items() if count == 0]
    heapq.heapify(ready)
    active = {}
    disk_blocked = False
    tick = start

    def progress(status):
        save(run / 'progress.json', {'status': status, 'pid': os.getpid(), 'target': TARGET,
             'done': len(done), 'total': len(plan), 'groups_done': dict(group_done),
             'proof_job_limit': args.proof_jobs,
             'failed': failures, 'running': sorted(active.values()), 'remaining_ready': len(ready),
             'free_gib': round(shutil.disk_usage(lib).free / 2**30, 2), 'session_elapsed_s': round(monotonic()-start, 1),
             'updated_unix': time()})

    def compile_module(name):
        row = plan[name]
        source = Path(row['source'])
        package_root = Path(row['sourceRoot'])
        cwd = package_root if is_package[name] else PROOF
        extra = (PACKAGE_ARGS.get(package_root.name, ()) if is_package[name]
                 else PROOF_ARGS.get(name.split('.')[0], ()))
        output = output_for(lib, name)
        output.parent.mkdir(parents=True, exist_ok=True)
        log = logs / f'{name}.log'
        if log.exists():
            log.rename(log.with_suffix(f'.{time():.0f}.previous.log'))
        memory = max(args.memory, ISOLATED_MEMORY.get(name, 0))
        cmd = [lean, '-j1', f'-M{memory}',
               f'--root={package_root}', *extra, '-o', str(output), str(source)]
        source_digest = digest(source)
        began = monotonic()
        with log.open('w') as stream:
            result = subprocess.run(cmd, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT)
            if result.returncode == 0 and not output.is_file():
                stream.write('Lean exited successfully without producing an OLean file\n')
                result.returncode = 1
        return {'name': name, 'returncode': result.returncode, 'seconds': round(monotonic()-began, 3),
                'source_sha256': source_digest, 'log': str(log), 'command': cmd}

    print(f'Cold source build: {TARGET}; {len(plan)} modules; {len(done)} resumed; '
          f'{args.proof_jobs} proof slots; only {lib} on LEAN_PATH', flush=True)
    progress('running')
    with history.open('a', buffering=1) as records, ThreadPoolExecutor(max_workers=args.jobs) as workers:
        while ready or active:
            held = []
            while (ready and len(active) < args.jobs and not disk_blocked
                   and not any(name in ISOLATED_MEMORY for name in active.values())):
                if shutil.disk_usage(lib).free < 5 * 2**30:
                    disk_blocked = True
                    print('Disk reserve reached. Stopping dispatch until there is more room.', flush=True)
                    break
                score, name = heapq.heappop(ready)
                if name in ISOLATED_MEMORY:
                    # Drain ordinary jobs before launching an isolated module.
                    if active:
                        held.append((score, name))
                        break
                    print(f'Building isolated module {name}', flush=True)
                    active[workers.submit(compile_module, name)] = name
                    break
                heavy = sum(not is_package[item] for item in active.values())
                if not is_package[name] and (heavy >= args.proof_jobs or len(active) >= mixed_job_limit):
                    held.append((score, name))
                    continue
                if is_package[name] and heavy and len(active) >= mixed_job_limit:
                    held.append((score, name))
                    continue
                active[workers.submit(compile_module, name)] = name
            for item in held:
                heapq.heappush(ready, item)
            if not active:
                break
            finished, _ = wait(active, timeout=10, return_when=FIRST_COMPLETED)
            for job in sorted(finished, key=active.__getitem__):
                name = active.pop(job)
                record = job.result()
                records.write(json.dumps(record, ensure_ascii=False) + '\n')
                if record['returncode'] != 0:
                    failures[name] = record['log']
                    print(f'FAILED {name}: {record["log"]}', flush=True)
                    progress('running')
                    continue
                done.add(name)
                group = 'package' if is_package[name] else 'proof'
                group_done[group] += 1
                for child in reverse[name]:
                    if child in togo:
                        togo[child] -= 1
                        if togo[child] == 0:
                            heapq.heappush(ready, (-rank[child], child))
                if len(done) % 100 == 0:
                    print(f'{len(done)}/{len(plan)} built after {monotonic()-start:.1f}s', flush=True)
            if monotonic() - tick > 8:
                progress('running')
                tick = monotonic()
    if failures or disk_blocked or len(done) != len(plan):
        progress('disk-limit' if disk_blocked else 'failed')
        raise SystemExit(1)
    progress('auditing')
    audit = run / 'Audit.lean'
    audit.write_text(STATEMENT_AUDIT.read_text() + f'\n#print axioms {TARGET_DECLARATION}\n')
    with (run/'audit.log').open('w') as log:
        result = subprocess.run([lean, '-j1', f'-M{args.memory}', f'--root={run}', str(audit)],
                                cwd=WORKTREE, env=env, stdout=log, stderr=subprocess.STDOUT)
    receipt = (run/'audit.log').read_text()
    axioms = re.search(r'depends on axioms: \[([^\]]+)\]', receipt)
    if result.returncode or not axioms or set(re.split(r',\s*', axioms[1])) != {'propext', 'Classical.choice', 'Quot.sound'}:
        progress('audit-failed')
        raise SystemExit(1)
    print(receipt, end='')
    with (run / 'audit-counts.log').open('w') as log:
        result = subprocess.run([lean, '-j1', f'-M{args.memory}', f'--root={TOOLING}', str(COUNT_AUDIT)],
                                cwd=WORKTREE, env=env, stdout=log, stderr=subprocess.STDOUT)
    if result.returncode:
        progress('audit-failed')
        raise SystemExit(1)
    print((run / 'audit-counts.log').read_text(), end='')
    progress('complete')
    print(f'Cold target and axiom audit passed after {monotonic()-start:.1f}s', flush=True)


if __name__ == '__main__':
    main()
