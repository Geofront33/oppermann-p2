#!/usr/bin/env python3
"""Fetch the proof replay inputs and rebuild the complete Lean proof from source."""

from argparse import ArgumentParser
import fcntl
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parent
PROOF = ROOT / 'oppermann-p2'
TOOLING = ROOT / 'audit/source_replay'
RUN = PROOF / '.lake/source-replay'
RELEASE = 'https://github.com/Geofront33/oppermann-p2/releases/download/lean-unified-replay'
CURRENT_RELEASE = 'https://github.com/Geofront33/oppermann-p2/releases/download/source-replay'
sys.path.insert(0, str(TOOLING))
from inputs import digest, pack_extra_inputs, prepare_current_inputs, prepare_inputs


def save_json(path, value):
    pending = path.with_suffix('.tmp')
    pending.write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')
    pending.replace(path)


def toolchain(env):
    lean = shutil.which('lean') or str(Path.home() / '.elan/bin/lean')
    if not Path(lean).is_file():
        raise FileNotFoundError('Install Elan to provide the Lean toolchain in oppermann-p2/lean-toolchain')
    prefix = subprocess.check_output([lean, '--print-prefix'], cwd=PROOF, env=env, text=True).strip()
    binary = Path(prefix) / 'bin/lean'
    version = subprocess.check_output([str(binary), '--version'], cwd=PROOF, env=env, text=True)
    expected = (PROOF / 'lean-toolchain').read_text().strip().rsplit(':v', 1)[1]
    if f'version {expected},' not in version:
        raise ValueError(f'Expected Lean {expected}, got {version.strip()}')
    return binary


def prepare_packages(manifest, packages):
    packages.mkdir(parents=True, exist_ok=True)
    receipts = []
    for package in json.loads(manifest.read_text())['packages']:
        name, url, commit = (package[key] for key in ('name', 'url', 'rev'))
        if package['type'] != 'git' or package['subDir'] is not None:
            raise ValueError(f'Unsupported Lake source layout for {name}')
        checkout = packages / name
        if not checkout.is_dir():
            print(f'Fetching {name} at {commit}', flush=True)
            with TemporaryDirectory(prefix=f'.{name}-', dir=packages) as staging:
                repo = Path(staging) / 'source'
                subprocess.run(['git', 'init', '--quiet', str(repo)], check=True)
                subprocess.run(['git', '-C', str(repo), 'fetch', '--quiet', '--depth=1', '--no-tags',
                                url, commit], check=True)
                subprocess.run(['git', '-C', str(repo), 'checkout', '--quiet', '--detach', 'FETCH_HEAD'], check=True)
                repo.rename(checkout)
        git = ['git', '-C', str(checkout)]
        current = subprocess.check_output(git + ['rev-parse', 'HEAD'], text=True).strip()
        tracked_changes = subprocess.check_output(git + ['status', '--porcelain', '-uno'], text=True).strip()
        if current != commit or tracked_changes:
            raise ValueError(f'Package source differs from pinned checkout: {checkout}')
        tree = subprocess.check_output(git + ['rev-parse', 'HEAD^{tree}'], text=True).strip()
        receipts.append({'name': name, 'url': url, 'commit': commit, 'tree': tree})
    return receipts


def validate_source_plan(path):
    with (TOOLING / 'current-plan.jsonl').open() as stream:
        expected = {row['name']: row for row in map(json.loads, stream)}
    with path.open() as stream:
        actual = {row['name']: row for row in map(json.loads, stream)}
    if actual.keys() != expected.keys():
        raise ValueError(f'Source closure differs from the published plan: '
                         f'{len(actual.keys() - expected.keys())} extra, '
                         f'{len(expected.keys() - actual.keys())} missing')
    for name, target in expected.items():
        row = actual[name]
        source = Path(row['source'])
        expected_root = path.parent if target['cwd'] == 'package' else ROOT
        imports = {n for n in row['imports'] if n.split('.')[0] not in {'Init', 'Lean', 'Std', 'Lake'}}
        if (source != expected_root / target['source'] or imports != set(target['imports'])
                or digest(source) != target['sha256']):
            raise ValueError(f'Source path, imports or SHA-256 differ for {name}')
        row['cwd'] = str(source.parent if target['cwd'] == 'source' else
                         Path(row['sourceRoot']) if target['cwd'] == 'package' else PROOF)
        row['source_sha256'] = target['sha256']
    path.write_text(''.join(json.dumps(row) + '\n' for row in actual.values()))
    print(f'Verified hashes and source closure for all {len(actual):,} modules', flush=True)


def prepare(args):
    env = {key: val for key, val in os.environ.items() if key not in ('LEAN_PATH', 'LEAN_SYSROOT', 'LEAN_SRC_PATH')}
    env['LEAN_NUM_THREADS'] = '1'
    lean = toolchain(env)
    for name in ['git', 'tar', 'zstd'] + ([] if args.assets_dir else ['curl']):
        if shutil.which(name) is None:
            raise FileNotFoundError(f'{name} is required for source replay')
    cache = RUN / 'inputs'
    cache.mkdir(exist_ok=True)
    prepare_inputs(ROOT, RELEASE, cache, args.assets_dir)
    prepare_current_inputs(ROOT, CURRENT_RELEASE, cache, args.assets_dir)
    input_manifests = [ROOT / 'SHA256SUMS', ROOT / 'oppermann-shared-inputs.tar.zst.sha256',
                       TOOLING / 'shared-inputs.sha256', PROOF / 'spaced-archives.sha256',
                       PROOF / 'spaced-assets.sha256', TOOLING / 'current-inputs.json',
                       TOOLING / 'current-plan.jsonl']
    save_json(RUN / 'input-provenance.json', {str(path.relative_to(ROOT)): digest(path) for path in input_manifests})
    packages = prepare_packages(PROOF / 'lake-manifest.json', RUN / 'packages')
    save_json(RUN / 'package-provenance.json', packages)
    for stem in ('oppermann-coarse-compact-profile-cert', 'oppermann-coarse-profile-cert'):
        (PROOF / 'generated-outputs' / stem / 'CoarseProfileReplay').mkdir(parents=True, exist_ok=True)
    subprocess.run([str(lean), '-j1', '--run', str(TOOLING / 'ColdPlan.lean'), str(ROOT), str(RUN)],
                   cwd=ROOT, env=env, check=True)
    validate_source_plan(RUN / 'plan.jsonl')
    return lean, env


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--assets-dir', type=Path, help='Use a local directory containing the proof replay assets')
    parser.add_argument('--prepare-only', action='store_true', help='Verify inputs and resolve imports without building modules')
    parser.add_argument('--resume', action='store_true', help='Verify and reuse this replay’s completed modules')
    parser.add_argument('--jobs', default=4, type=int, help='Total parallel module limit')
    parser.add_argument('--proof-jobs', default=2, type=int, help='Parallel proof module limit')
    parser.add_argument('--memory', default=15500, type=int, help='Lean memory limit per process in MiB')
    parser.add_argument('--pack-extra-inputs', nargs=2, type=Path, metavar=('SOURCE_ROOT', 'OUTPUT_TAR'),
                        help='Assemble the additional certificate inputs from an existing source tree')
    args = parser.parse_args()
    if args.pack_extra_inputs:
        pack_extra_inputs(ROOT, *args.pack_extra_inputs)
        return
    if not 0 < args.proof_jobs <= args.jobs or args.memory <= 0:
        parser.error('require 0 < --proof-jobs <= --jobs and a positive --memory')
    RUN.mkdir(parents=True, exist_ok=True)
    with (RUN / 'replay.lock').open('a') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            parser.error(f'A replay is already running in {RUN}')
        if (RUN / 'lib').exists() and not (args.resume or args.prepare_only):
            parser.error(f'This checkout already has a source build in {RUN}. Pass --resume to continue.')
        if args.resume and not args.prepare_only and not (RUN / 'lib').is_dir():
            parser.error(f'This checkout has no source build to resume in {RUN}.')
        lean, env = prepare(args)
        if not args.prepare_only:
            command = [sys.executable, '-u', str(TOOLING / 'rebuild.py'), '--lean', str(lean),
                       '--run-dir', str(RUN), '--jobs', str(args.jobs), '--proof-jobs', str(args.proof_jobs),
                       '--memory', str(args.memory)]
            if args.resume:
                command.append('--resume')
            subprocess.run(command, cwd=ROOT, env=env, pass_fds=(lock.fileno(),), check=True)


if __name__ == '__main__':
    try:
        main()
    except (OSError, RuntimeError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f'source replay: {error}')
