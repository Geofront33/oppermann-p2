#!/usr/bin/env python3
"""Reprice the finite bridge with additional eligible implicit sieve stages."""

import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_quadratic_rebate800_wide_rows import source_for_intervals
from scout_quadratic_phase_merge import profile, substitute
from scout_quadratic_rebate800_group_merge import NATIVE_INPUTS, rebate800_header
from scout_quadratic_row_path import CUBIC_PROFILE, ORDINARY, intervals, proposals, shortest_cover


def reprice(candidates, phases, through, cubic_mass=True):
    source = NATIVE_INPUTS / 'terminal.cpp'
    code = source_for_intervals(source, candidates)
    code = substitute(code, 'for (int a = 256; a < 8192;)', f'for (int a = 256; a < {through};)')
    code = substitute(code, 'ceildiv(nextFee - fee, 12001);',
                      'ceildiv(nextFee - fee, k + 1 < 5120 ? 12001 : 44000);')
    with TemporaryDirectory(prefix='oppermann-late-stages-') as directory:
        work = Path(directory)
        native = work / 'terminal.cpp'
        native.write_text(code)
        (work / 'terminal_sieve.hpp').write_text(rebate800_header(source, cubic_mass))
        (work / 'lean-hard.bin').symlink_to(NATIVE_INPUTS / 'lean-hard.bin')
        executable = work / 'terminal'
        subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++20', '-O3', '-fsanitize=signed-integer-overflow',
                        '-fno-sanitize-recover=signed-integer-overflow', '-I', str(source.parent),
                        native, '-o', executable], check=True)
        phase_words = [str(value) for pair in phases for value in pair]
        result = subprocess.run([executable, '1', '7440', '128', '0', *phase_words], cwd=work,
                                text=True, capture_output=True)
    records = [tuple(map(int, line[4:].split())) for line in result.stderr.splitlines() if line.startswith('row ')]
    if result.returncode not in (0, 1) or [row[:2] for row in records] != candidates:
        raise RuntimeError(result.stderr[-4000:])
    for lo, hi, gross, square, debit, margin in records:
        if gross - square - debit != margin:
            raise ValueError(f'inconsistent directed arithmetic for {(lo, hi)}')
    stages, = [int(line.split()[1]) for line in result.stderr.splitlines() if line.startswith('stages ')]
    return stages, records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--basis', type=Path, default=ORDINARY / 'row-path-scout/cover146-1952.tsv')
    parser.add_argument('--phases', type=profile, default=CUBIC_PROFILE)
    parser.add_argument('--through', type=int, default=9680)
    parser.add_argument('--late-width', type=int, default=8)
    parser.add_argument('--linear-mass', action='store_true', help='retain the original implicit group coefficients')
    parser.add_argument('--fixed-cover', action='store_true')
    parser.add_argument('--max-width', type=int, default=96)
    parser.add_argument('--reserve', type=int, default=1)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--ledger', type=Path)
    args = parser.parse_args()
    if (args.through < 8192 or args.late_width < 2 or (args.through - 8192) % args.late_width
            or args.through > 10000 or args.reserve < 1):
        parser.error('choose a whole number of late blocks between 8192 and 10000 and a positive reserve')
    basis = intervals(args.basis)
    candidates = basis if args.fixed_cover else proposals(basis, args.max_width, True)
    phases = [*args.phases, (8192, args.late_width)]
    print(f'{len(candidates)} candidate intervals through sieve score {args.through}', flush=True)
    stages, ledger = reprice(candidates, phases, args.through, not args.linear_mass)
    cover = shortest_cover(ledger, args.reserve)
    print(json.dumps(dict(through=args.through, late_width=args.late_width, stages=stages,
                          tested=len(ledger), rows=len(cover),
                          minimum=min(cover, key=lambda row: row[-1]) if cover else None)), flush=True)
    for path, rows in ((args.ledger, ledger), (args.output, cover)):
        if path:
            path.write_text(''.join('\t'.join(map(str, row)) + '\n' for row in rows))
    if not cover:
        raise SystemExit(1)


if __name__ == '__main__':
    main()
