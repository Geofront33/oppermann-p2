"""Replay D9 with divisor density profiles in the analytic pair estimate."""

import mmap
import os
import runpy
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from check_dyadic_adaptive import read_bounds
from check_dyadic_band import ARCHIVE, Q, build_programs, write_lanes
from check_dyadic_coarse import MASTER, WIDTH
from check_dyadic_pair import TOP, multiply, physical_refunds, up


START, END = 1982, 2210
EXPECTED_MINIMUM = (326145510, 1982)
MINIMUM_Z = 160
RATIO = 27**4, 27**4 + 11
PROJECT = Path(__file__).resolve().parent
CHOICES = PROJECT / 'data' / 'dyadic-profile-levels.txt'


def lower_mass(v):
    previous = v - 1
    log_lower = 69 * previous // 400
    return max(0, Q // previous - up(Q, 2 * previous**2) - up(650 * Q, log_lower**5))


def square_debit(a, z):
    near = (1 << (z // 4)) - 1
    far = 1 << (a // 24)
    return up(31 * z * Q * (far + 2 * near), 50 * near * far)


def profile_refunds(work, source, selected, *, locate_primes=False, weighted_support=False):
    compiler = os.environ.get('CXX', 'c++')
    program = work / 'dyadic_profile_pairs'
    defines = ['-DOP_WEIGHTED_SUPPORT'] if weighted_support else []
    subprocess.run([compiler, '-std=c++20', '-O3', '-fsanitize=signed-integer-overflow',
                    '-fno-sanitize-recover=signed-integer-overflow', *defines, '-I', source,
                    PROJECT / 'dyadic_profile_pairs.cpp', '-o', program], check=True)
    controls = ''.join(f'{a} {z} {y}\n' for a, (_, z, y) in sorted(selected.items()))
    args = [program, '--locate-primes'] if locate_primes else [program]
    output = subprocess.check_output(args, input=controls, text=True)
    result = {}
    for line in output.splitlines():
        a, z, y, *boxes = line.split()
        a, z, y = int(a), int(z), int(y)
        if a in result or selected.get(a) != (a, z, y):
            raise ValueError(f'wrong profile inputs at quarter-score {a}')
        credits = {}
        for box in boxes:
            p, q, credit = map(int, box.split(':'))
            if (p, q) in credits or not z // 4 <= p < q or credit <= 0:
                raise ValueError(f'invalid pair rectangle at quarter-score {a}')
            credits[p, q] = credit
        result[a] = credits
    if result.keys() != selected.keys():
        raise ValueError('incomplete pair profiles')
    return result


def replay(work, archive):
    source = build_programs(work, archive, ('wheel_corners', 'cofactors'))
    selected, bounds = read_bounds(work, source, CHOICES, START, END)
    analytic = profile_refunds(work, source, selected)
    first = min(z for _, z, _ in selected.values())
    lane_path = write_lanes(work, MASTER, WIDTH, first, TOP)
    weighted = runpy.run_path(str(source / 'terminal.py'))['weighted']
    cumulative = [0] * (MINIMUM_Z + 1)
    for v in range(MINIMUM_Z + 1, WIDTH // 4 + 1):
        cumulative.append(cumulative[-1] + lower_mass(v))

    minimum = Q, -1
    with lane_path.open('rb') as stream, mmap.mmap(stream.fileno(), 0, access=mmap.ACCESS_READ) as data:
        if len(data) != (TOP - first + 1) * 2 * WIDTH * 8:
            raise ValueError('unexpected cofactor table size')
        with memoryview(data).cast('Q') as words:
            for a in range(START, END):
                _, z, y = selected[a]
                j = a + 1
                offset = 2 * (MASTER - a) + 16
                if not 0 <= offset < offset + 4 * y < WIDTH:
                    raise ValueError(f'invalid cofactor addresses at {a}')
                lane = 2 * (z - first) * WIDTH + offset
                rough = Q - words[lane + WIDTH]
                if not 0 <= rough <= Q:
                    raise ValueError(f'invalid rough mass at {a}')
                debit = 0
                for i, (model, error) in enumerate(bounds[a, z, y], z // 4):
                    lo, hi = max(z, 4 * i), min(y, 4 * i + 4)
                    direct = sum(multiply(weighted(v, y), Q + words[lane + 4 * v])
                                 for v in range(lo + 1, hi + 1))
                    debit += min(model + error, direct)
                physical = physical_refunds(words, cumulative, first, offset, j, z, y, ratio=RATIO)
                for key, credit in analytic[a].items():
                    physical[key] = max(physical.get(key, 0), credit)
                gross = rough * (Q * (3 * y - j) // y) // Q
                margin = gross - debit - square_debit(a, z) + sum(physical.values())
                if margin <= 0:
                    raise ValueError(f'nonpositive D9 numerator {margin} at quarter-score {a}')
                minimum = min(minimum, (margin, a))
    if minimum != EXPECTED_MINIMUM:
        raise ValueError(f'unexpected least D9 numerator and quarter-score {minimum}')
    print(f'Both halves certified for all {END - START} quarter-score cells in [{START}, {END}).')
    print(f'Least D9 numerator {minimum[0]} at quarter-score {minimum[1]}.')


if __name__ == '__main__':
    if len(sys.argv) > 2:
        sys.exit(f'usage: {sys.argv[0]} [numerical-verification.tar.gz]')
    if sys.byteorder != 'little':
        sys.exit('the journal replay requires a little-endian machine')
    archive = Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else ARCHIVE
    with TemporaryDirectory(prefix='oppermann-d9-profile-') as work:
        replay(Path(work), archive)
