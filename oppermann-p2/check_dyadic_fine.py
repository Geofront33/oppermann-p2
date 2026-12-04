"""Replay the half-interval D9 cells with sixteenth-bit physical bounds."""

import mmap
import runpy
import sys
from functools import cache
from pathlib import Path
from tempfile import TemporaryDirectory

from check_dyadic_adaptive import read_bounds
from check_dyadic_band import ARCHIVE, Q, build_programs, write_lanes
from check_dyadic_coarse import MASTER, WIDTH
from check_dyadic_pair import TOP, multiply, physical_refunds, up
from check_dyadic_profile import MINIMUM_Z, RATIO, lower_mass, profile_refunds, square_debit


START, END = 1977, 1982
EXPECTED_MINIMUM = 34871345, 1977
CHOICES = Path(__file__).resolve().parent / 'data' / 'dyadic-fine-levels.txt'


@cache
def fine_mark_mass(s, y):
    previous = s - 1
    log_lower = 69 * previous // 1600
    mass = (up(Q, previous) - Q // (2 * previous**2) + up(Q, 3 * previous**3)
            + up(650 * Q, log_lower**5))
    return min(multiply(up(Q * (4 * y - previous), 4 * y), mass),
               max(0, mass - Q // (4 * y)))


def fine_mark_bound(words, lane, lo, hi, y, weighted):
    """Upper marked mass, allowing either subdivision of each unit score."""
    total = 0
    for v in range(lo + 1, hi + 1):
        coarse = multiply(weighted(v, y), Q + words[lane + 4 * v])
        fine = sum(multiply(fine_mark_mass(s, y), Q + words[lane + s])
                   for s in range(4 * (v - 1) + 1, 4 * v + 1))
        total += min(coarse, fine)
    return total


@cache
def fine_lower_mass(s):
    previous = s - 1
    log_lower = 69 * previous // 1600
    return max(0, Q // previous - up(Q, 2 * previous**2) - up(650 * Q, log_lower**5))


def fine_physical_refunds(words, first, offset, j, z, y):
    """Sum disjoint sixteenth-bit tiles inside each binary prime rectangle."""
    ratio_numerator, ratio_denominator = RATIO
    refund_limit = 4 * (j - y)
    max_pair_score = min(WIDTH - 1 - offset, refund_limit - 1)
    result = {}
    for s in range(4 * z + 1, 4 * TOP + 1):
        v = (s + 3) // 4
        mass_p = fine_lower_mass(s)
        if mass_p == 0:
            continue
        p_bit = (s - 1) // 16
        max_reciprocal = up(Q, 1 << p_bit)
        lane = (2 * (v - first) + 1) * WIDTH + offset + s
        for t in range(s, min(max_pair_score - s, 4 * y) + 1):
            error = words[lane + t]
            if error >= Q:
                continue
            diagonal = s == t
            mass_q = fine_lower_mass(t)
            if diagonal:
                mass_q = max(0, mass_q - max_reciprocal)
            numerator = (mass_p * mass_q * (Q - error) * z * ratio_numerator
                         * (refund_limit - s - t))
            denominator = Q**2 * v * ratio_denominator * 4 * y * (2 if diagonal else 1)
            key = p_bit, (t - 1) // 16
            result[key] = result.get(key, 0) + numerator // denominator
    return result


def replay(work, archive, choices=CHOICES, start=START, end=END, expected_minimum=EXPECTED_MINIMUM,
           *, locate_primes=False, weighted_support=False):
    source = build_programs(work, archive, ('wheel_corners', 'cofactors'))
    selected, bounds = read_bounds(work, source, choices, start, end, weighted_support=weighted_support)
    analytic = profile_refunds(work, source, selected, locate_primes=locate_primes,
                              weighted_support=weighted_support)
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
            for a in range(start, end):
                _, z, y = selected[a]
                j = a + 1
                offset = 2 * (MASTER - a) + 16
                if not MINIMUM_Z <= z < TOP or not 2 * y <= j < 3 * y or j > z + 2 * y:
                    raise ValueError(f'inadmissible row at {a}')
                if not 0 <= offset < offset + 4 * y < WIDTH:
                    raise ValueError(f'invalid cofactor addresses at {a}')
                lane = 2 * (z - first) * WIDTH + offset
                rough = Q - words[lane + WIDTH]
                if not 0 <= rough <= Q:
                    raise ValueError(f'invalid rough mass at {a}')
                debit = 0
                for i, (model, error) in enumerate(bounds[a, z, y], z // 4):
                    lo, hi = max(z, 4 * i), min(y, 4 * i + 4)
                    direct = fine_mark_bound(words, lane, lo, hi, y, weighted)
                    debit += min(model + error, direct)
                credits = physical_refunds(words, cumulative, first, offset, j, z, y, ratio=RATIO)
                for refinements in (fine_physical_refunds(words, first, offset, j, z, y), analytic[a]):
                    for key, credit in refinements.items():
                        credits[key] = max(credits.get(key, 0), credit)
                gross = rough * (Q * (3 * y - j) // y) // Q
                margin = gross - debit - square_debit(a, z) + sum(credits.values())
                if margin <= 0:
                    raise ValueError(f'nonpositive D9 numerator {margin} at quarter-score {a}')
                minimum = min(minimum, (margin, a))
    if expected_minimum is not None and minimum != expected_minimum:
        raise ValueError(f'unexpected least D9 numerator and quarter-score {minimum}')
    print(f'Both halves certified for all {end - start} quarter-score cells in [{start}, {end}).')
    print(f'Least D9 numerator {minimum[0]} at quarter-score {minimum[1]}.')


if __name__ == '__main__':
    if len(sys.argv) > 2:
        sys.exit(f'usage: {sys.argv[0]} [numerical-verification.tar.gz]')
    if sys.byteorder != 'little':
        sys.exit('the journal replay requires a little-endian machine')
    archive = Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else ARCHIVE
    with TemporaryDirectory(prefix='oppermann-d9-fine-') as work:
        replay(Path(work), archive)
