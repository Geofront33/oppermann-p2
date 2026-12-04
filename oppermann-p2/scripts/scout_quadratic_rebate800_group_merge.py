#!/usr/bin/env python3
"""Replay coarser prime groups in the rebate-800 finite sieve with directed costs."""

import argparse
import json
import os
from pathlib import Path
from struct import iter_unpack, unpack_from
import subprocess
from tempfile import TemporaryDirectory

from check_quadratic_compressed_shared import suffix_moments
from check_quadratic_head_chords import prefix_cost
from check_quadratic_rebate800_fee_envelope import shared_heads, tail_upper
from check_quadratic_rebate800_ordinary_two import HEAD, simplified_source
from gen_joint_implicit_centered import centered_term, rounded_up
from scout_quadratic_phase_merge import profile, substitute
from scout_quadratic_rebate800_endpoints import ARCHIVE, PANELS


NATIVE_INPUTS = ARCHIVE / 'ordinary-two/native-inputs'
ROWS = ((4, 29504, 31168), (1, 31168, 31296))
DEFAULT_PROFILE = '1600:1,2816:4,3200:4,6400:8,7680:16'
TAIL_GUARD_COST = 75_000


def rebate800_header(source, cubic_mass):
    header = (source.parent / 'terminal_sieve.hpp').read_text()
    header = substitute(header, 'constexpr int D = -944;', 'constexpr int D = -800;')
    if cubic_mass:
        # Bound log(1+d/u) by its cubic Taylor polynomial and keep the endpoint excess.
        header = substitute(header, '  i64 hi = ceildiv(i128(Q) * offset, u) + ceildiv(Q, Y);', '''  const i128 d = offset, t = u;
  const i64 hi = ceildiv(i128(Q) * (6 * d * t * t - 3 * d * d * t + 2 * d * d * d),
                        6 * t * t * t) + ceildiv(Q, Y);''')
    return header


def compile_worker(source, work, cubic_mass):
    native = work / 'terminal.cpp'
    native.write_text(simplified_source(source))
    (work / 'terminal_sieve.hpp').write_text(rebate800_header(source, cubic_mass))
    worker = work / 'terminal'
    subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++20', '-O3', '-fsanitize=signed-integer-overflow',
                    '-fno-sanitize-recover=signed-integer-overflow', '-I', str(source.parent), native, '-o', worker],
                   check=True)
    return worker


def tail_prices(work, ledger):
    tails = {}
    prices = {}
    for width, first, last in ROWS:
        tape = list(iter_unpack('<QI', (work / f'tail-{width}.bin').read_bytes()))
        raw = [value for value, _ in tape]
        tails[width] = [route for _, route in tape]
        base = 8193 - (last - width - first)
        if len(raw) != last - 400 - 8193:
            raise ValueError(f'wrong tail tape length for width {width}')
        moments = suffix_moments(raw, base)
        for lo, hi, *_ in ledger:
            if first <= lo < last:
                start, shift, trim = last - width - lo, lo - first, hi - 400
                prices[lo] = rounded_up(raw[start], trim), tail_upper(raw, moments, base, start, shift, trim)
    if tails[4][:-3] != tails[1][131:]:
        raise ValueError('the two widths disagree on a common physical tail route')
    return list(zip(*(prices[lo] for lo, *_ in ledger), strict=True))


def head_envelopes(work, ledger, reserve):
    data = (work / 'head-fees.bin').read_bytes()
    if len(data) != 8 * HEAD * len(ledger):
        raise ValueError('incomplete head tape')
    rows = [unpack_from(f'<{HEAD}Q', data, 8 * HEAD * i) for i in range(len(ledger))]
    masses = [int.from_bytes(word, 'little') for word, in iter_unpack(
        '16s', (ARCHIVE.parent / 'head-chords/bank-masses.bin').read_bytes())]
    first_tail, tails = tail_prices(work, ledger)
    caps = [gross - square - TAIL_GUARD_COST - tail
            for (_, _, gross, square, _, _), tail in zip(ledger, tails, strict=True)]

    def budget(index, cost, seam):
        lo, hi, *_ = ledger[index]
        return caps[index] - cost - centered_term(8192, seam, first_tail[index]), lo, hi

    exact_slack = [budget(i, prefix_cost(row, masses), row[-1]) for i, row in enumerate(rows)]
    if any(slack > ledger[i][-1] for i, (slack, _, _) in enumerate(exact_slack)):
        raise ValueError('shared tail charge below the corresponding directed row charge')

    old_boundaries = []
    for first, stop in zip((0, *PANELS[:-1]), PANELS):
        merged = tuple(map(max, zip(*rows[first:stop], strict=True)))
        cost = prefix_cost(merged, masses)
        old_boundaries.append(min(budget(i, cost, merged[-1]) for i in range(first, stop)))
    result = {
        'tail_guard_cost': TAIL_GUARD_COST,
        'minimum_shared_tail_margin': min(exact_slack),
        'minimum_old_panel_margin': min(old_boundaries),
    }
    if min(exact_slack)[0] >= reserve:
        groups = list(shared_heads(rows, masses, [cap - reserve for cap in caps], first_tail))
        result['panels'] = [dict(start=start, stop=stop, cost=cost, seam=words[-1], margin=slack + reserve)
                            for start, stop, words, cost, slack in groups]
        result['minimum_new_panel_margin'] = min(group['margin'] for group in result['panels'])
    return result


def replay(worker, hard_bank, work, schedule, sample, reserve):
    work.mkdir()
    (work / 'lean-hard.bin').symlink_to(hard_bank)
    full = str(int(not sample))
    command = [worker, full, '7440', '128', full, *(str(value) for pair in schedule for value in pair)]
    run = subprocess.run(command, cwd=work, capture_output=True, text=True)
    diagnostics = run.stderr.splitlines()
    if run.returncode not in (0, 1) or not diagnostics or not diagnostics[0].startswith('stages '):
        raise RuntimeError(run.stderr)
    groups = int(diagnostics[0].split()[1])
    ends = [start for start, _ in schedule[1:]] + [8192]
    if groups != sum((stop - start) // width for (start, width), stop in zip(schedule, ends)):
        raise ValueError('the native stage count disagrees with the proposed partition')
    rows = [tuple(map(int, line.split())) for line in run.stdout.splitlines()]
    interval_grid = [(lo, lo + width) for width, start, stop in ROWS for lo in range(start, stop, width)]
    if sample:
        interval_grid = [row for row in interval_grid if row[0] in (29504, 30808, 31164, 31168, 31295)]
    if [row[:2] for row in rows] != interval_grid:
        raise ValueError('the native replay has incomplete or unordered score rows')
    result = dict(schedule=schedule, groups=groups, rows=len(rows), minimum_row_margin=min(rows, key=lambda row: row[-1]))
    ledger = None
    if not sample:
        ledger = [tuple(map(int, line.split()[1:])) for line in diagnostics if line.startswith('row ')]
        if [(lo, hi, net) for lo, hi, _, _, _, net in ledger] != rows:
            raise ValueError('native row margins and the cost ledger disagree')
        result.update(head_envelopes(work, ledger, reserve))
    return result, ledger


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('profiles', type=profile, nargs='*')
    parser.add_argument('--source', type=Path, default=NATIVE_INPUTS / 'terminal.cpp')
    parser.add_argument('--hard-bank', type=Path, default=NATIVE_INPUTS / 'lean-hard.bin')
    parser.add_argument('--sample', action='store_true', help='test five boundary rows only')
    parser.add_argument('--cubic-mass', action='store_true', help='use a cubic upper bound for the reciprocal mass')
    parser.add_argument('--reserve', type=int, default=500_000, help='minimum integer residual for greedy head panels')
    parser.add_argument('--output', type=Path, help='store margins and panel accounting in this directory')
    args = parser.parse_args()
    schedules = args.profiles or [profile(DEFAULT_PROFILE)]
    if args.reserve < 1:
        parser.error('--reserve must be positive')
    if args.output:
        args.output.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix='oppermann-rebate800-group-merge-') as temporary:
        work = Path(temporary)
        worker = compile_worker(args.source.resolve(), work, args.cubic_mass)
        for index, schedule in enumerate(schedules):
            result, ledger = replay(worker, args.hard_bank.resolve(), work / str(index), schedule, args.sample, args.reserve)
            result['cubic_mass'] = args.cubic_mass
            print(json.dumps(result), flush=True)
            if args.output:
                label = '_'.join(f'{start}-{width}' for start, width in schedule)
                if args.cubic_mass:
                    label += '_cubic'
                (args.output / f'{label}.json').write_text(json.dumps(result, indent=2) + '\n')
                if ledger:
                    (args.output / f'{label}.tsv').write_text(''.join('\t'.join(map(str, row)) + '\n' for row in ledger))


if __name__ == '__main__':
    main()
