"""Replay the finite joint sieve for the two Oppermann half-intervals."""

import argparse
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parent
DEFAULT_ARCHIVE = ROOT.parent / 'legendre-p2-journal' / 'numerical-verification.tar.gz'
# Mode, score endpoints, D, log_2(z), maximum row width.
BANDS = (
    ('--earlier', 13000, 22196, -672, 16, 128),
    ('--implicit', 22196, 25684, -752, 15, 64),
    ('--fine', 25684, 26108, -748, 14, 64),
)


def replay(archive, work, show_rows):
    subprocess.run(['tar', '-xf', archive, '-C', work,
                    'numerical-verification/finite'], check=True)
    source = work / 'numerical-verification' / 'finite'
    with (ROOT / 'joint-half.patch').open('rb') as patch:
        subprocess.run(['patch', '-s', '-F', '0', 'shared.cpp'],
                       cwd=source, stdin=patch, check=True)
    compiler = os.environ.get('CXX', 'c++')
    flags = ['-std=c++20', '-O3', '-fsanitize=signed-integer-overflow',
             '-fno-sanitize-recover=signed-integer-overflow']
    for name in ('wheel_corners', 'shared'):
        subprocess.run([compiler, *flags, source / f'{name}.cpp', '-o', work / name],
                       check=True)
    wheel = work / 'wheel2310.bin'
    subprocess.run([work / 'wheel_corners', '2310', wheel], check=True)
    subprocess.run([sys.executable, source / 'geometry.py', wheel], check=True)

    previous = BANDS[0][1]
    for mode, lower, upper, d, z, width in BANDS:
        if lower != previous:
            raise ValueError('gap between joint bands')
        output = subprocess.check_output([work / 'shared', mode, str(lower), str(upper),
                                          str(d), str(z), str(width)], cwd=work, text=True)
        rows = [tuple(map(int, line.split())) for line in output.splitlines()]
        for start, end, margin, _, _ in rows:
            if start != previous or start >= end or margin <= 0:
                raise ValueError(f'invalid joint row [{start},{end}] with margin {margin}')
            previous = end
        if previous != upper:
            raise ValueError(f'joint band does not reach {upper}')
        lo, hi, minimum, _, _ = min(rows, key=lambda row: row[2])
        print(f'{len(rows)} rows [{lower},{upper}], minimum {minimum} on [{lo},{hi}]')
        if show_rows:
            print(output, end='')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path, nargs='?', default=DEFAULT_ARCHIVE)
    parser.add_argument('--rows', action='store_true', help='print each row and its margin')
    args = parser.parse_args()
    with TemporaryDirectory(prefix='oppermann-joint-') as directory:
        replay(args.archive.resolve(), Path(directory), args.rows)
