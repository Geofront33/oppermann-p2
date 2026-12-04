"""Replay the Greaves half-interval certificate from the journal supplement."""

import argparse
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


PROJECT = Path(__file__).resolve().parent
ARCHIVE = PROJECT.parent / 'legendre-p2-journal' / 'numerical-verification.tar.gz'
# Each family specifies start, end, width, cutoff exponent, and the expected minimum.
FAMILIES = (
    (7040, 9216, 128, 9, 11855966746),
    (9216, 10496, 128, 10, 6450633050),
    (10496, 11648, 128, 11, 2789219029),
    (11648, 12544, 128, 12, 553086072),
    (12544, 13056, 64, 12, 3130672361),
)


def replay(work, archive):
    subprocess.run(['tar', '-xf', archive, '-C', work, 'numerical-verification/finite'],
                   check=True)
    source = work / 'numerical-verification' / 'finite'
    with (PROJECT / 'greaves-half.patch').open('rb') as patch:
        subprocess.run(['patch', '-s', '-f', '-F', '0', 'greaves.cpp'],
                       cwd=source, stdin=patch, check=True)
    subprocess.run([sys.executable, source / 'geometry.py'], check=True)
    program = work / 'greaves-half'
    subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++20', '-O3',
                    '-fsanitize=signed-integer-overflow', '-fno-sanitize-recover=signed-integer-overflow',
                    source / 'greaves.cpp', '-o', program], check=True)

    seen, rows = 7040, 0
    for start, stop, width, bits, expected in FAMILIES:
        if start != seen or width <= 0 or (stop - start) % width or start >= stop:
            raise ValueError(f'invalid family [{start}, {stop}]')
        margins = []
        for lo in range(start, stop, width):
            hi = lo + width
            args = [program, str(lo), str(hi), str(bits)]
            result = subprocess.run(args, check=True, text=True, stdout=subprocess.PIPE)
            words = result.stdout.split()
            if words[:3] != ['span', str(lo), str(hi)] or words[-2] != 'net':
                raise ValueError(f'unexpected replay row {result.stdout!r}')
            margins.append((int(words[-1]), lo, hi))
        minimum, lo, hi = min(margins)
        if minimum != expected or minimum <= 0:
            raise ValueError(f'unexpected minimum {minimum} on [{lo}, {hi}]')
        print(f'{len(margins)} rows [{start}, {stop}], minimum {minimum} at [{lo}, {hi}]')
        seen, rows = stop, rows + len(margins)
    if seen != 13056 or rows != 51 or not (2**55 - 1 < 39 * 10**15 < 2**102 - 1):
        raise ValueError('incorrect coverage or overlap with the finite base')
    print('Both halves certified for 2^55 - 1 <= n <= 2^102 - 1.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path, default=ARCHIVE, nargs='?')
    args = parser.parse_args()
    with TemporaryDirectory(prefix='oppermann-greaves-') as work:
        replay(Path(work), args.archive.resolve())
