#!/usr/bin/env python3
"""Rebuild the ordinary rebate-800 marked replay from the checked stage-38 seed."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

from gen_quadratic_rebate800_coverage_prefix import ROOT, chain, render


PHASE = Path('data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase/ordinary-two')
SEED = 38
LAST = 2336
SCAN = re.compile(r'HalfTerminalQuadraticRebate800OrdinaryScan(?:PackedHead)?(?:Batch|Reads)(\d+)To')
BOUNDARY = re.compile(r'OrdinaryBoundary(\d+)\.')
SEGMENTS = (
    (39, 1216, 2, 32, ()),
    (1217, 1217, 1, 1, ('--extended-children',)),
    (1218, 1224, 2, 8, ('--extended-children',)),
    (1225, 1960, 2, 32, ('--quadratic-runs', '--full-child-runs')),
    (1961, 2136, 1, 32, ('--quadratic-runs', '--full-child-runs')),
    (2137, 2336, 2, 32, ('--quadratic-runs', '--full-child-runs')),
)


def link_siblings(source, target, omit):
    target.mkdir(parents=True, exist_ok=True)
    for item in source.iterdir():
        if not omit(item.name):
            (target/item.name).symlink_to(item, target_is_directory=item.is_dir())


def replay_scan(name):
    match = SCAN.match(name)
    return match is not None and int(match[1]) >= SEED


def replay_boundary(name):
    match = BOUNDARY.match(name)
    return name.startswith('VerifiedPrefix.') or (match is not None and int(match[1]) >= SEED)


def prepare_workspace(workspace, seed_library):
    library = workspace/'lean'
    link_siblings(seed_library, library, lambda name: not name.startswith('OppermannP2.'))
    link_siblings(seed_library/'OppermannP2', library/'OppermannP2',
                  lambda name: name == 'FiniteTerminalHead' or replay_scan(name))
    link_siblings(seed_library/'OppermannP2/FiniteTerminalHead',
                  library/'OppermannP2/FiniteTerminalHead', replay_boundary)
    source = ROOT/'data'
    target = workspace/'data'
    for component in PHASE.parts[1:]:
        link_siblings(source, target, lambda name: name == component)
        source, target = source/component, target/component
    link_siblings(source, target, lambda name: re.fullmatch(r'stage\d+-endpoint\.bin', name) is not None)
    (workspace/'OppermannP2/FiniteTerminalHead').mkdir(parents=True)
    return library


def verify_native_inputs(path):
    for row in (path/'SHA256SUMS').read_text().splitlines():
        expected, filename = row.split(maxsplit=1)
        if sha256((path/filename).read_bytes()).hexdigest() != expected:
            raise ValueError(f'archived replay input differs from its SHA-256: {filename}')


def run_replay(workspace, library, lean, through, memory, packed_head):
    env = os.environ.copy()
    original_paths = [Path(path).resolve() for path in env.get('LEAN_PATH', '').split(os.pathsep) if path]
    env['LEAN_PATH'] = os.pathsep.join(map(str, (library, *original_paths)))
    env['PATH'] = os.pathsep.join((str(lean.parent), env.get('PATH', '')))
    env['LEAN_NUM_THREADS'] = '1'
    phase = workspace/PHASE
    native = phase/'native-inputs'
    source = workspace/'OppermannP2'
    compiled = library/'OppermannP2'
    receipt = Path('OppermannP2/HalfTerminalQuadraticRebate800StateReceipt.lean')
    receipt_module = library/receipt.with_suffix('.olean')
    if not receipt_module.is_file():
        subprocess.run([lean, '-j1', f'-M{memory}', '--root', ROOT, '-o', receipt_module, ROOT/receipt],
                       cwd=workspace, env=env, check=True)
    generator = ROOT/'scripts/gen_quadratic_rebate800_ordinary_stage.py'
    for first, last, block, bundle, flags in SEGMENTS:
        if first > through:
            break
        command = [sys.executable, '-u', '-B', generator, native/'terminal.cpp', native/'lean-hard.bin',
                   phase, source, '--stage', str(first), '--through', str(min(last, through)),
                   '--scan-output', source, '--block-size', str(block), '--module-stages', str(bundle),
                   '--olean-dir', compiled, '--lean-memory', str(memory), '--independent', '--full-stage-reads',
                   *flags]
        if packed_head and first >= 2137:
            command.append('--packed-head')
        subprocess.run(command, cwd=workspace, env=env, check=True)
    final, modules = chain(compiled, through, source, packed_head)
    if final != through:
        raise RuntimeError(f'physical replay modules connect through {final}, expected {through}')
    proof = source/'FiniteTerminalHead/VerifiedPrefix.lean'
    proof.write_text(render(final, modules))
    subprocess.run([lean, '-j1', f'-M{memory}', '-o', compiled/'FiniteTerminalHead/VerifiedPrefix.olean', proof],
                   cwd=workspace, env=env, check=True)
    print(f'Kernel-checked CoveredStages 25000 0 {final+1} in {proof}', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('workspace', type=Path, help='new or empty directory for replay files')
    parser.add_argument('--through', type=int, metavar=f'{SEED+1}..{LAST}', default=LAST)
    parser.add_argument('--lean-memory', type=int, default=17000)
    parser.add_argument('--seed-library', type=Path, default=ROOT/'.lake/build/lib/lean')
    parser.add_argument('--packed-head', action='store_true',
                        help='use the optional packed head checker from stage 2137')
    args = parser.parse_args()
    if not SEED < args.through <= LAST:
        parser.error(f'--through must be between {SEED+1} and {LAST}')
    lean = shutil.which('lean')
    if not lean:
        parser.error('run this script in the project Lean environment, for example with lake env')
    seed_library = args.seed_library.resolve()
    if not (seed_library/'OppermannP2/FiniteTerminalHead/FirstThirtyNineCoverage.olean').is_file():
        parser.error('the compiled stage-38 seed FirstThirtyNineCoverage is missing')
    if args.packed_head and args.through >= 2137 and not (
        seed_library/'OppermannP2/HalfTerminalQuadraticRebate800PackedHead.olean'
    ).is_file():
        parser.error('build HalfTerminalQuadraticRebate800PackedHead in the seed library first')
    workspace = args.workspace.resolve()
    workspace.mkdir(parents=True, exist_ok=True)
    if any(workspace.iterdir()):
        parser.error('the replay directory must be empty')
    verify_native_inputs(ROOT/PHASE/'native-inputs')
    library = prepare_workspace(workspace, seed_library)
    run_replay(workspace, library, Path(lean).absolute(), args.through, args.lean_memory, args.packed_head)


if __name__ == '__main__':
    main()
