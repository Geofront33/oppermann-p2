"""Replay the five-column sieve certificate for both half-intervals."""

import argparse
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


PROJECT = Path(__file__).resolve().parent
ARCHIVE = PROJECT.parent / 'legendre-p2-journal' / 'numerical-verification.tar.gz'
FAMILIES = ((25984, 28320, 16), (28320, 29504, 4))


def replay(work, archive):
    subprocess.run(['tar', '-xf', archive, '-C', work, 'numerical-verification/finite'],
                   check=True)
    source = work / 'numerical-verification' / 'finite'
    with (PROJECT / 'terminal-half.patch').open('rb') as patch:
        subprocess.run(['patch', '-s', '-f', '-F', '0'], cwd=source, stdin=patch, check=True)
    cxx = os.environ.get('CXX', 'c++')
    for name in ('wheel_corners', 'terminal'):
        subprocess.run([cxx, '-std=c++20', '-O3', '-fsanitize=signed-integer-overflow',
                        '-fno-sanitize-recover=signed-integer-overflow',
                        source / f'{name}.cpp', '-o', work / name], check=True)
    wheel_data = work / 'wheel2310.bin'
    subprocess.run([work / 'wheel_corners', '2310', wheel_data], check=True)
    subprocess.run([sys.executable, source / 'geometry.py', wheel_data], check=True)
    result = subprocess.run([work / 'terminal'], cwd=work, check=True, text=True,
                            stdout=subprocess.PIPE)
    rows = [tuple(map(int, line.split())) for line in result.stdout.splitlines()]
    expected = [(lo, lo + width) for start, end, width in FAMILIES
                for lo in range(start, end, width)]
    if len(rows) != 442 or [(lo, hi) for lo, hi, _ in rows] != expected:
        raise ValueError('incorrect row intervals')
    minimum, lo, hi = min((value, lo, hi) for lo, hi, value in rows)
    if (minimum, lo, hi) != (527772, 29500, 29504):
        raise ValueError(f'unexpected global minimum {minimum} on [{lo}, {hi}]')
    for start, end, _ in FAMILIES:
        family = [(value, lo, hi) for lo, hi, value in rows if start <= lo < end]
        local, lo, hi = min(family)
        print(f'{len(family)} rows [{start}, {end}], minimum {local} at [{lo}, {hi}]')
    print(f'Global minimum {minimum} at [29500, 29504].')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path, default=ARCHIVE, nargs='?')
    args = parser.parse_args()
    with TemporaryDirectory(prefix='oppermann-terminal-') as work:
        replay(Path(work), args.archive.resolve())
