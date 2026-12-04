"""Replay D9 with adaptive upper and lower sieves on marked primes."""

import os
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from check_dyadic_adaptive import read_bounds
from check_dyadic_band import ARCHIVE, build_programs
from check_dyadic_pair import read_pair_models, replay_rows


START, END = 2210, 2283
EXPECTED_MINIMUM = 154128243, 2210
PROJECT = Path(__file__).resolve().parent
CHOICES = PROJECT / 'data' / 'dyadic-double-levels.txt'


def adaptive_pair_models(work, source):
    cxx = os.environ.get('CXX', 'c++')
    executable = work / 'dyadic_adaptive_pair_model'
    subprocess.run([cxx, '-std=c++20', '-O3', '-fsanitize=signed-integer-overflow',
                    '-fno-sanitize-recover=signed-integer-overflow', '-I', source,
                    PROJECT / 'dyadic_adaptive_pair_model.cpp', '-o', executable], check=True)
    output = subprocess.check_output([executable], text=True)
    return {v: errors for v, *errors in (map(int, line.split()) for line in output.splitlines())}


def replay(work, archive):
    source = build_programs(work, archive, ('wheel_corners', 'cofactors'))
    models = read_pair_models(work, source)
    selected, bounds = read_bounds(work, source, CHOICES, START, END)
    adaptive_models = adaptive_pair_models(work, source)
    if adaptive_models.keys() != models.keys() or any(
        len(adaptive_models[v]) != len(models[v]) for v in models
    ):
        raise ValueError('adaptive pair model does not match the original grid')
    models = {v: [min(original, adaptive) for original, adaptive in zip(errors, adaptive_models[v])]
              for v, errors in models.items()}
    minimum, score = replay_rows(work, source, models, selected, bounds, START, END, weighted_pair=True)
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
    with TemporaryDirectory(prefix='oppermann-d9-double-') as work:
        replay(Path(work), archive)
