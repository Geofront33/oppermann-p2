"""Replay the half-interval D9 certificate for heights [627, 651)."""

import mmap
import os
import runpy
import subprocess
import sys
from functools import cache
from pathlib import Path
from tempfile import TemporaryDirectory

from check_dyadic_band import ARCHIVE, Q, build_programs, write_lanes
from check_dyadic_coarse import MASTER, PATCH, WIDTH, quarter_decay


START, END, TOP = 2508, 2604, 430
PROJECT = Path(__file__).resolve().parent
CHOICES = PROJECT / 'data' / 'dyadic-lower-levels.txt'
EXPECTED_MINIMUM = 77021806, 2531


def read_bins(work, source):
    with PATCH.open('rb') as patch:
        subprocess.run(['patch', '-s', '-p1'], cwd=source, stdin=patch, check=True)
    cxx = os.environ.get('CXX', 'c++')
    executable = work / 'dyadic_marked_bins'
    subprocess.run([cxx, '-std=c++20', '-O3', '-I', source, PROJECT / 'dyadic_marked_bins.cpp',
                    '-o', executable], check=True)
    with CHOICES.open('r') as choices:
        output = subprocess.check_output([executable], stdin=choices, text=True)
    rows = []
    for line in output.splitlines():
        anchor, z, y, *bins = line.split()
        costs = tuple(tuple(map(int, band.split(':'))) for band in bins)
        rows.append((int(anchor), int(z), int(y), costs))
    return sorted(rows, reverse=True)


def replay(work, archive):
    source = build_programs(work, archive, ('wheel_corners', 'cofactors'))
    rows = read_bins(work, source)
    first = min(row[1] for row in rows)
    lanes_path = write_lanes(work, MASTER, WIDTH, first, TOP)
    terminal = runpy.run_path(str(source / 'terminal.py'))
    up, lower, weighted, mesh = (terminal[name] for name in ('up', 'lower', 'weighted', 'mesh'))
    cumulative = [0]
    for score in range(1, WIDTH // 4 + 1):
        cumulative.append(cumulative[-1] + lower(score))

    @cache
    def weights(lo, hi, y):
        return tuple((v, weighted(v, y)) for v in range(lo + 1, hi + 1))

    minimum = Q, -1
    with lanes_path.open('rb') as lanes, mmap.mmap(lanes.fileno(), 0, access=mmap.ACCESS_READ) as data:
        if len(data) != (TOP - first + 1) * 2 * WIDTH * 8:
            raise ValueError('unexpected cofactor table size')
        with memoryview(data).cast('Q') as words:
            for a in range(START, END):
                offset = 2 * (MASTER - a) + 16
                j = a + 1
                best = -Q
                for anchor, z, y, bins in rows:
                    if not 0 <= a - anchor <= 16 or not 2 * y <= j < 3 * y or j > z + 2 * y:
                        continue
                    if not first <= z < TOP or offset + 4 * y >= WIDTH:
                        raise ValueError(f'invalid cofactor address at quarter-score {a}')
                    lane = 2 * (z - first) * WIDTH + offset
                    rough = Q - words[lane + WIDTH]
                    if not 0 <= rough <= Q:
                        raise ValueError(f'invalid rough mass at quarter-score {a}')
                    decay = quarter_decay(a - anchor)
                    debit = 0
                    for i, (model, error) in enumerate(bins, z // 4):
                        lo, hi = max(z, 4 * i), min(y, 4 * i + 4)
                        direct = sum(up(weight * (Q + words[lane + 4 * v]), Q)
                                     for v, weight in weights(lo, hi, y))
                        debit += min(model + up(error * decay, Q), direct)
                    refund, _, _ = mesh(words, cumulative, offset, WIDTH, first, j, z, y, TOP, 1, 1)
                    gross = rough * (Q * (3 * y - j) // y) // Q
                    best = max(best, gross - debit - 1 + refund)
                if best <= 0:
                    raise ValueError(f'no positive D9 margin at quarter-score {a}: {best}')
                minimum = min(minimum, (best, a))
    if minimum != EXPECTED_MINIMUM:
        raise ValueError(f'unexpected minimum: {minimum}')
    print(f'Both halves certified for all {END - START} quarter-score cells in [{START}, {END}).')
    print(f'Least D9 numerator {minimum[0]} at quarter-score {minimum[1]}.')


if __name__ == '__main__':
    if len(sys.argv) > 2:
        sys.exit(f'usage: {sys.argv[0]} [numerical-verification.tar.gz]')
    if sys.byteorder != 'little':
        sys.exit('the journal replay requires a little-endian machine')
    archive = Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else ARCHIVE
    with TemporaryDirectory(prefix='oppermann-d9-lower-') as work:
        replay(Path(work), archive)
