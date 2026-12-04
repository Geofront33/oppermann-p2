"""Replay the finite sieve with block occupancy and grouped mark bounds."""

import argparse
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from check_terminal_half import ARCHIVE, PROJECT


START, END, WIDTH = 30116, 30616, 4
EXPECTED_MINIMUM = 389715, 30612, 30616


def replay(work, archive):
    subprocess.run(['tar', '-xf', archive, '-C', work, 'numerical-verification/finite'],
                   check=True)
    source = work / 'numerical-verification' / 'finite'
    patches = (
        'terminal-half.patch',
        'terminal-edge.patch',
        'terminal-residual.patch',
        'terminal-batch.patch',
    )
    for name in patches:
        with (PROJECT / name).open('rb') as patch:
            subprocess.run(['patch', '-s', '-f', '-F', '0'], cwd=source, stdin=patch,
                           check=True)
    compiler = os.environ.get('CXX', 'c++')
    flags = ['-std=c++20', '-O3', '-fsanitize=signed-integer-overflow',
             '-fno-sanitize-recover=signed-integer-overflow']
    for name in ('wheel_corners', 'terminal'):
        subprocess.run([compiler, *flags, source / f'{name}.cpp', '-o', work / name],
                       check=True)
    wheel = work / 'wheel2310.bin'
    subprocess.run([work / 'wheel_corners', '2310', wheel], check=True)
    subprocess.run([sys.executable, source / 'geometry.py', wheel], check=True)
    output = subprocess.check_output([work / 'terminal'], cwd=work, text=True)
    rows = [tuple(map(int, line.split())) for line in output.splitlines()]
    expected = [(lo, lo + WIDTH) for lo in range(START, END, WIDTH)]
    if [(lo, hi) for lo, hi, _ in rows] != expected:
        raise ValueError('unexpected covered rows')
    minimum = min((value, lo, hi) for lo, hi, value in rows)
    if minimum != EXPECTED_MINIMUM:
        raise ValueError(f'unexpected minimum {minimum}')
    value, lo, hi = minimum
    print(f'{len(rows)} rows [{START}, {END}], minimum {value} at [{lo}, {hi}].')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path, nargs='?', default=ARCHIVE)
    args = parser.parse_args()
    with TemporaryDirectory(prefix='oppermann-terminal-batch-') as work:
        replay(Path(work), args.archive.resolve())
