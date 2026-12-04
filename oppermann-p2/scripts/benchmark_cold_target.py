#!/usr/bin/env python3
"""Plan or replay matched Lean target builds with isolated project artifacts."""

import argparse
from collections import deque
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from functools import cache
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
from time import perf_counter


ROOT = Path(__file__).resolve().parents[1]
PROJECT_CACHE = ROOT / '.lake/build/lib/lean'
GIB = 2**30
ARTIFACTS = ('.olean', '.olean.server', '.olean.private', '.ir.sig', '.ir')
BASELINE_TARGET = 'OppermannP2.Analytic.VerifiedWide174Target'
STANDARD_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def module_path(module):
    return Path(*module.split('.'))


def artifacts(library, module):
    stem = library / module_path(module)
    return [file for suffix in ARTIFACTS if (file := stem.with_suffix(suffix)).is_file()]


def fingerprint(files):
    result = {}
    for path in sorted(files):
        info = path.stat()
        result[str(path)] = [info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns]
    return result


def external_environment(upstream):
    inherited = os.environ.get('LEAN_PATH', '').split(os.pathsep)
    paths = list(dict.fromkeys(Path(path).resolve() for path in [*upstream, *inherited] if path))
    paths = [path for path in paths if not path.is_relative_to(ROOT / '.lake/build')]
    return {**os.environ, 'LEAN_PATH': os.pathsep.join(map(str, paths)), 'LEAN_NUM_THREADS': '1'}


def read_graph(lean, env, targets):
    output = subprocess.check_output(
        [lean, '-j1', '--run', 'scripts/plan_cold_lean_graph.lean', *targets.values()],
        cwd=ROOT, env=env, text=True,
    )
    graph = {state['module']: state for state in json.loads(output)}
    return graph


def closure(graph, target):
    seen, pending = set(), [target]
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            pending.extend(graph[name]['imports'])
    return seen


def project_dependencies(graph, selected):
    @cache
    def through_external(name):
        found = set()
        for imported in graph[name]['imports']:
            if graph[imported]['owned']:
                found.add(imported)
            else:
                found.update(through_external(imported))
        return frozenset(found)

    return {name: tuple(sorted(through_external(name) & selected)) for name in sorted(selected)}


def compiled_size(cache_dir, modules):
    allocated = logical = 0
    missing = []
    for name in sorted(modules):
        files = artifacts(cache_dir, name)
        if not files or not files[0].name.endswith('.olean'):
            missing.append(name)
        for file in files:
            info = file.stat()
            allocated += info.st_blocks * 512
            logical += info.st_size
    return {'allocated_bytes': allocated, 'logical_bytes': logical, 'missing_estimate': missing}


def link_shared(output, cache_dir, shared):
    for name in sorted(shared):
        files = artifacts(cache_dir, name)
        if not files or not files[0].name.endswith('.olean'):
            raise RuntimeError(f'missing shared artifact {name} in {cache_dir}')
        for file in files:
            dest = output / file.relative_to(cache_dir)
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.symlink_to(file)


def compile_modules(lean, env, output, logs, dependencies, args):
    queue = TopologicalSorter(dependencies)
    queue.prepare()
    completed = []
    time_options = '-lp' if platform.system() == 'Darwin' else '-p'
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        pending = deque()
        running = {}

        def check_module(name):
            if shutil.disk_usage(output).free < args.reserve_gib * GIB:
                raise RuntimeError(f'disk reserve reached before {name}')
            source = module_path(name).with_suffix('.lean')
            target = output / source.with_suffix('.olean')
            target.parent.mkdir(parents=True, exist_ok=True)
            log = logs / f'{name}.log'
            before = perf_counter()
            with log.open('w') as stream:
                result = subprocess.run(
                    ['/usr/bin/time', time_options, lean, '-j1', f'-M{args.memory}', '-o', str(target), str(source)],
                    cwd=ROOT, env=env, stdout=stream, stderr=subprocess.STDOUT,
                )
            if result.returncode:
                raise RuntimeError(f'failed {name}, see {log}')
            text = log.read_text()
            timing = re.findall(r'^(user|sys) (\d+(?:\.\d+)?)$', text, re.MULTILINE)
            cpu = {kind: float(seconds) for kind, seconds in timing}
            rss = re.search(r'^\s*(\d+)\s+maximum resident set size$', text, re.MULTILINE)
            footprint = re.search(r'^\s*(\d+)\s+peak memory footprint$', text, re.MULTILINE)
            return {'module': name, 'seconds': perf_counter() - before, 'log': str(log),
                    'user_seconds': cpu['user'], 'system_seconds': cpu['sys'],
                    'max_rss_bytes': int(rss[1]) if rss else None,
                    'peak_footprint_bytes': int(footprint[1]) if footprint else None}

        while queue.is_active():
            pending.extend(queue.get_ready())
            while pending and len(running) < args.jobs:
                name = pending.popleft()
                running[pool.submit(check_module, name)] = name
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for job in sorted(done, key=running.__getitem__):
                name = running.pop(job)
                completed.append(job.result())
                queue.done(name)
                if len(completed) % 100 == 0 or len(completed) == len(dependencies):
                    print(f'{len(completed)}/{len(dependencies)} compiled', flush=True)
    return completed


def mac_swap():
    if platform.system() == 'Darwin':
        return subprocess.check_output(['/usr/sbin/sysctl', '-n', 'vm.swapusage'], text=True).strip()
    return None


def audit_target(lean, env, work, module, theorem, memory):
    if not theorem:
        return None
    audit = work / 'Audit.lean'
    audit.write_text(f'import {module}\n\nexample : OppermannP2.Target := {theorem}\n#print axioms {theorem}\n')
    before = perf_counter()
    result = subprocess.run(
        [lean, '-j1', f'-M{memory}', f'--root={work}', str(audit)],
        cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    (work / 'audit.log').write_text(result.stdout)
    axiom_match = re.search(r'depends on axioms: \[([^\]]*)\]', result.stdout)
    axioms = set(re.split(r',\s*', axiom_match[1])) if axiom_match else set()
    reported = axiom_match or 'does not depend on any axioms' in result.stdout
    if result.returncode or not reported or not axioms <= STANDARD_AXIOMS:
        raise RuntimeError(f'target type or axiom check failed, see {work / "audit.log"}')
    return {'theorem': theorem, 'seconds': perf_counter() - before, 'axioms': sorted(axioms)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('candidate', help='candidate Lean target module')
    parser.add_argument('--baseline', default=BASELINE_TARGET)
    parser.add_argument('--baseline-theorem', default='OppermannP2.oppermann_p2_wide174')
    parser.add_argument('--candidate-theorem')
    parser.add_argument('--upstream', action='append', default=[], help='prepend a fixed external library root')
    parser.add_argument('--run', choices=('baseline', 'candidate', 'common'), help='omit for a graph report only')
    parser.add_argument('--scope', choices=('full', 'exclusive'), default='exclusive')
    parser.add_argument('--shared-cache', type=Path, default=PROJECT_CACHE,
                        help='common artifacts for an exclusive run')
    parser.add_argument('--output', type=Path, help='new directory for the run or graph report')
    parser.add_argument('--jobs', type=int, default=2)
    parser.add_argument('--memory', type=int, default=15500, help='Lean memory limit per worker in MiB')
    parser.add_argument('--reserve-gib', type=float, default=2.0, help='keep this much disk space free')
    args = parser.parse_args()
    if args.jobs < 1 or args.memory < 1 or args.reserve_gib <= 0:
        parser.error('jobs, memory and disk reserve must be positive')
    if args.run and not args.output:
        parser.error('--run requires a new --output directory')
    if args.run == 'candidate' and not args.candidate_theorem:
        parser.error('a candidate run requires the name of its closed target theorem')
    lean = shutil.which('lean')
    if not lean:
        parser.error('run in the project Lean environment, for example with lake env')

    targets = {'baseline': args.baseline, 'candidate': args.candidate}
    env = external_environment(args.upstream)
    graph = read_graph(lean, env, targets)
    closures = {mode: closure(graph, target) for mode, target in targets.items()}
    owned = {mode: {name for name in names if graph[name]['owned']} for mode, names in closures.items()}
    shared = owned['baseline'] & owned['candidate']
    for name, direct in project_dependencies(graph, owned['baseline'] | owned['candidate']).items():
        if name in shared and not set(direct) <= shared:
            raise RuntimeError(f'common set is not dependency-closed at {name}')

    sets = {
        'common': shared,
        'baseline_full': owned['baseline'], 'candidate_full': owned['candidate'],
        'baseline_exclusive': owned['baseline'] - shared, 'candidate_exclusive': owned['candidate'] - shared,
    }
    report = {
        'targets': targets, 'lean': subprocess.check_output([lean, '--version'], text=True).strip(),
        'host': platform.platform(), 'jobs': args.jobs, 'lean_threads': 1, 'lean_memory_mib': args.memory,
        'upstream_search_path': env['LEAN_PATH'].split(os.pathsep),
        'external_module_count': {mode: len(names - owned[mode]) for mode, names in closures.items()},
        'sets': {name: {'count': len(modules), **compiled_size(PROJECT_CACHE, modules)}
                 for name, modules in sets.items()},
    }
    print(json.dumps(report, indent=2), flush=True)
    if not args.output:
        return
    output = args.output.resolve()
    if output.is_relative_to(ROOT / '.lake'):
        parser.error('--output must be outside the project .lake directory')
    output.mkdir(parents=True, exist_ok=False)
    (output / 'graph.json').write_text(json.dumps(graph, sort_keys=True, separators=(',', ':')) + '\n')
    for name, modules in sets.items():
        (output / f'{name}.txt').write_text(''.join(module + '\n' for module in sorted(modules)))
    (output / 'plan.json').write_text(json.dumps(report, indent=2) + '\n')
    if not args.run:
        return

    key = args.run if args.run == 'common' else f'{args.run}_{args.scope}'
    compile_set = sets[key]
    borrowed = shared if args.run != 'common' and args.scope == 'exclusive' else set()
    estimate = report['sets'][key]['allocated_bytes']
    free = shutil.disk_usage(output).free
    if estimate + args.reserve_gib * GIB > free:
        raise RuntimeError(f'{key} needs about {estimate/GIB:.2f} GiB plus disk reserve, {free/GIB:.2f} GiB available')
    lib = output / 'lib'
    logs = output / 'logs'
    (lib / 'OppermannP2').mkdir(parents=True)
    logs.mkdir()
    link_shared(lib, args.shared_cache.resolve(), borrowed)
    shared_files = {path for name in borrowed for path in artifacts(args.shared_cache.resolve(), name)}
    common_modules = closures['baseline'] & closures['candidate']
    phase_modules = common_modules if args.run == 'common' else closures[args.run]
    phase_oleans = {Path(graph[name]['path']).resolve() for name in phase_modules if not graph[name]['owned']}
    external_files = {path for olean in phase_oleans for path in artifacts(olean.parent, olean.stem)}
    source_files = {ROOT / graph[name]['path'] for name in compile_set | borrowed}
    data_dirs = [ROOT / name for name in ('data', 'greaves-data', 'initial-data')]
    data_dirs.append(ROOT.parent / 'legendre-p2/lean/greaves-data')
    data_files = {path for folder in data_dirs for path in folder.rglob('*')
                  if path.suffix not in ('.log', '.md') and path.is_file()}
    tracked = source_files | external_files | shared_files | data_files
    original = fingerprint(tracked)
    (output / 'input-files.json').write_text(json.dumps(original, sort_keys=True) + '\n')
    common_sources = {ROOT / graph[name]['path'] for name in shared}
    common_oleans = {Path(graph[name]['path']).resolve() for name in common_modules - shared}
    common_external = {path for olean in common_oleans for path in artifacts(olean.parent, olean.stem)}
    common_inputs = common_sources | common_external | shared_files | data_files
    (output / 'shared-input-files.json').write_text(
        json.dumps({str(path): original[str(path)] for path in common_inputs}, sort_keys=True) + '\n')
    env['LEAN_PATH'] = os.pathsep.join((str(lib), env['LEAN_PATH']))

    swap_before = mac_swap()
    before = perf_counter()
    completed = compile_modules(lean, env, lib, logs, project_dependencies(graph, compile_set), args)
    elapsed = perf_counter() - before
    swap_after = mac_swap()
    axiom_audit = None
    if args.run != 'common':
        theorem = args.baseline_theorem if args.run == 'baseline' else args.candidate_theorem
        axiom_audit = audit_target(lean, env, output, targets[args.run], theorem, args.memory)
    final_inputs = fingerprint(path for path in tracked if path.exists())
    changed = sorted(path for path, signature in original.items() if final_inputs.get(path) != signature)
    user_seconds = sum(item['user_seconds'] for item in completed)
    system_seconds = sum(item['system_seconds'] for item in completed)
    result = {'phase': key, 'compile_seconds': elapsed,
              'user_seconds': user_seconds, 'system_seconds': system_seconds,
              'total_cpu_seconds': user_seconds + system_seconds,
              'max_worker_rss_bytes': max((item['max_rss_bytes'] or 0 for item in completed), default=0),
              'max_worker_footprint_bytes': max((item['peak_footprint_bytes'] or 0 for item in completed), default=0),
              'host_swap_before': swap_before, 'host_swap_after': swap_after,
              'compiled': completed, 'audit': axiom_audit, 'changed_inputs': changed}
    (output / 'result.json').write_text(json.dumps(result, indent=2) + '\n')
    if changed:
        raise RuntimeError(f'{len(changed)} snapshotted files changed, see {output / "result.json"}')
    max_footprint = result['max_worker_footprint_bytes']
    if max_footprint:
        footprint = f'{max_footprint/GIB:.2f} GiB peak worker footprint'
    else:
        footprint = 'worker footprint unavailable'
    print(f'{key}: {elapsed:.2f}s wall, {result["total_cpu_seconds"]:.2f}s CPU, '
          f'{footprint} ({len(completed)} modules), audit: {axiom_audit}', flush=True)


if __name__ == '__main__':
    main()
