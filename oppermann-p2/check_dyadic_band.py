"""Replay the D9 certificate for both half-intervals, using the journal supplement."""

import mmap
import os
import runpy
import shutil
import subprocess
import sys
from math import isqrt
from pathlib import Path
from tempfile import TemporaryDirectory


ARCHIVE = (Path(__file__).resolve().parent.parent / 'legendre-p2-journal'
           / 'numerical-verification.tar.gz')
Q = 2**43
MARKED_HEIGHT = 3555
LOWER_HEIGHT, UPPER_HEIGHT = 3591, 3593
MASTER, WIDTH = 14432, 28913
Z, Y, DP, DQ, TOP = 1436, 7062, 64, 256, 1560
EXPECTED_TERMS = (8781111239809, 8425924859677, 15659188412,
                  15677464930, 81142685212, 21216735, 9)
EXPECTED_MARGINS = (117333844309, 112446223930)


def build_programs(work, archive, names):
    subprocess.run(['tar', '-xf', archive, '-C', work,
                    'numerical-verification/dyadic'], check=True)
    source = work / 'numerical-verification' / 'dyadic'
    cxx = os.environ.get('CXX', 'c++')
    for name in names:
        subprocess.run([cxx, '-std=c++20', '-O3', source / f'{name}.cpp',
                        '-o', work / name], check=True)
    return source


def write_lanes(work, master, width, first, last):
    wheel = work / 'wheel.bin'
    if not wheel.exists():
        subprocess.run([work / 'wheel_corners', '2310', wheel], check=True)
    lane_path = work / f'{master}-{first}-{last}.lanes'
    with lane_path.open('wb') as lanes:
        subprocess.run([work / 'cofactors', wheel, str(master), str(width),
                        str(first), str(last)], stdout=lanes, check=True)
    return lane_path


def replay(work, archive):
    source = build_programs(work, archive, ('wheel_corners', 'cofactors', 'front'))

    # Reuse the marked-prime level choices at their original anchor.
    row = next(row for row in (source / 'choices' / 'terminal.txt').read_text().splitlines()
               if row.split()[0] == str(MARKED_HEIGHT))
    if tuple(map(int, row.split()[2:])) != (Z, Y, DP, DQ, TOP):
        raise ValueError('unexpected journal row')
    choices = work / 'choices'
    choices.mkdir()
    (choices / 'terminal.txt').write_text(row + '\n')
    levels = f'{MARKED_HEIGHT}.levels'
    shutil.copyfile(source / 'choices' / levels, choices / levels)
    front = subprocess.check_output([work / 'front', choices], text=True)
    marked_height, model, original_error = map(int, front.split())
    if marked_height != MARKED_HEIGHT:
        raise ValueError('unexpected marked-prime anchor')

    lane_path = write_lanes(work, MASTER, WIDTH, Z, TOP)

    terminal = runpy.run_path(str(source / 'terminal.py'))
    up, lower, weighted = (terminal[name] for name in ('up', 'lower', 'weighted'))
    cumulative = [0]
    for j in range(1, WIDTH // 4 + 1):
        cumulative.append(cumulative[-1] + lower(j))
    offset = 2 * (MASTER - 4 * LOWER_HEIGHT) + 16
    reference = 4 * LOWER_HEIGHT
    with lane_path.open('rb') as lanes, mmap.mmap(lanes.fileno(), 0, access=mmap.ACCESS_READ) as data:
        if len(data) != (TOP - Z + 1) * 2 * WIDTH * 8:
            raise ValueError('unexpected cofactor table size')
        with memoryview(data).cast('Q') as words:
            rough = Q - words[WIDTH + offset]
            top_marks = sum(
                up(weighted(j, Y) * (Q + words[offset + 4 * j]), Q)
                for j in range(4 * ((Y + 3) // 4 - 21) + 1, Y + 1)
            )
            refund, growth, boxes = terminal['mesh'](
                words, cumulative, offset, WIDTH, Z, reference, Z, Y, TOP, DP, DQ
            )

    terms = rough, model, original_error, top_marks, refund, growth, boxes
    if terms != EXPECTED_TERMS:
        raise ValueError(f'unexpected D9 terms {terms}')
    print('B M E_3555 T F G boxes')
    print(*terms)
    print('height J gross marked_error top_marks squares pair_credit margin')

    def score_terms(height, score):
        if not 2 * Y <= score < 3 * Y or score > Z + 2 * Y:
            raise ValueError(f'inadmissible score {score}')
        gross = rough * (Q * (3 * Y - score) // Y) // Q
        error = up(4 * original_error * terminal['decay'](height - MARKED_HEIGHT), Q)
        credit = refund + (score - reference) * growth
        return gross, error, credit, gross - model - error - top_marks - 1

    margins = []
    for height in range(LOWER_HEIGHT, UPPER_HEIGHT):
        score = 4 * (height + 1)
        gross, error, credit, without_credit = score_terms(height, score)
        margin = without_credit + credit
        print(height, score, gross, error, top_marks, 1, credit, margin)
        margins.append(margin)
    if tuple(margins) != EXPECTED_MARGINS or min(margins) <= 0:
        raise ValueError(f'unexpected D9 margins {margins}')

    # A more precise score upper bound applies to [3592, 3592.25).
    score = 4 * 3592 + 1
    _, _, credit, without_credit = score_terms(3592, score)
    if (without_credit, without_credit + credit) != (34864098483, 116112867370):
        raise ValueError(f'unexpected narrow-band margins at {score}')
    print(f'[3592,3592.25) {score}: margin without credit {without_credit}, '
          f'with credit {without_credit + credit}')


if __name__ == '__main__':
    if len(sys.argv) > 2:
        sys.exit(f'usage: {sys.argv[0]} [numerical-verification.tar.gz]')
    if sys.byteorder != 'little':
        sys.exit('the journal replay requires a little-endian machine')
    archive = Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else ARCHIVE
    with TemporaryDirectory(prefix='oppermann-d9-') as work:
        replay(Path(work), archive)
    lower_n = isqrt(2**LOWER_HEIGHT)
    upper_n = isqrt(2**UPPER_HEIGHT) - 1
    if not lower_n < 5 * 10**540 <= upper_n:
        raise ValueError('the dyadic band does not overlap the established tail')
    print(f'Both halves certified on isqrt(2^{LOWER_HEIGHT}) <= n <= isqrt(2^{UPPER_HEIGHT}) - 1.')
