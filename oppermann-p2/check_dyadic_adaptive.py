"""Replay the dyadic D9 cells with adaptive Bonferroni orders."""

import os
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from check_dyadic_band import ARCHIVE, build_programs
from check_dyadic_coarse import PATCH
from check_dyadic_pair import read_pair_models, replay_rows


START, END = 2283, 2301
EXPECTED_MINIMUM = 183927016, 2283
PROJECT = Path(__file__).resolve().parent
CHOICES = PROJECT / 'data' / 'dyadic-adaptive-levels.txt'


def read_bounds(work, source, choices_path=CHOICES, start=START, end=END,
                *, weighted_support=False):
    shutil.copyfile(PROJECT / 'dyadic_marked_bins.cpp', source / 'dyadic_marked_bins.cpp')
    for path in (PATCH, PROJECT / 'dyadic-weighted.patch'):
        with path.open('rb') as patch:
            subprocess.run(['patch', '-s', '-f', '-F', '0', '-p1'], cwd=source,
                           stdin=patch, check=True)

    cxx = os.environ.get('CXX', 'c++')
    executable = work / 'dyadic_adaptive_bins'
    defines = ['-DOP_WEIGHTED_SUPPORT'] if weighted_support else []
    subprocess.run([cxx, '-std=c++20', '-O3', '-fsanitize=signed-integer-overflow',
                    '-fno-sanitize-recover=signed-integer-overflow', *defines, '-I', source,
                    PROJECT / 'dyadic_adaptive_bins.cpp', '-o', executable], check=True)

    rows = [tuple(map(int, line.split())) for line in choices_path.read_text().splitlines()]
    if sorted(row[0] for row in rows) != list(range(start, end)):
        raise ValueError('incomplete or duplicate adaptive quarter-score choices')
    selected = {a: (a, z, y) for a, z, y, *_ in rows}
    rows.sort(key=lambda row: (row[3], row[4], row[1], row[0]))
    data = ''.join(' '.join(map(str, row)) + '\n' for row in rows)
    output = subprocess.check_output([executable], input=data, text=True)
    bounds = {}
    for line in output.splitlines():
        a, z, y, _, _, *bins = line.split()
        key = tuple(map(int, (a, z, y)))
        costs = tuple(tuple(map(int, entry.split(':'))) for entry in bins)
        if len(costs) != (key[2] + 3) // 4 - key[1] // 4:
            raise ValueError(f'incomplete adaptive marked-prime bits at quarter-score {a}')
        bounds[key] = costs
    if set(bounds) != set(selected.values()):
        raise ValueError('adaptive marked-prime bounds do not match the chosen rows')
    return selected, bounds


def replay(work, archive):
    source = build_programs(work, archive, ('wheel_corners', 'cofactors'))
    models = read_pair_models(work, source)
    selected, bounds = read_bounds(work, source)
    minimum, score = replay_rows(work, source, models, selected, bounds, START, END)
    if (minimum, score) != EXPECTED_MINIMUM:
        raise ValueError(f'unexpected minimum {(minimum, score)}')
    print(f'Both halves certified for all {END - START} quarter-score cells in [{START}, {END}).')
    print(f'Least D9 numerator {minimum} at quarter-score {score}.')


if __name__ == '__main__':
    if len(sys.argv) > 2:
        sys.exit(f'usage: {sys.argv[0]} [numerical-verification.tar.gz]')
    if sys.byteorder != 'little':
        sys.exit('the journal replay requires a little-endian machine')
    archive = Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else ARCHIVE
    with TemporaryDirectory(prefix='oppermann-d9-adaptive-') as work:
        replay(Path(work), archive)
