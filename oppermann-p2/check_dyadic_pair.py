"""Replay D9 with a lower Rosser sieve on pairs of marked primes."""

import mmap
import os
import runpy
import subprocess
import sys
from functools import cache
from math import isqrt
from pathlib import Path
from tempfile import TemporaryDirectory

from check_dyadic_band import ARCHIVE, Q, build_programs, write_lanes
from check_dyadic_coarse import MASTER, WIDTH, quarter_decay
from check_dyadic_weighted import read_bins


START, END, TOP = 2301, 2364, 430
NORMAL = 36**4
PROJECT = Path(__file__).resolve().parent
CHOICES = PROJECT / 'data' / 'dyadic-pair-levels.txt'


def up(numerator, denominator):
    return (numerator + denominator - 1) // denominator


def multiply(left, right):
    return up(left * right, Q)


def upper_root(value):
    square = Q * value
    lower = isqrt(square)
    return lower + (lower * lower < square)


@cache
def power_32(exponent):
    """Return ceil(Q * 2**(exponent/32)) by repeated integer square roots."""
    if exponent < -(43 * 32):
        return 1
    target = 1 << (43 * 32 + exponent)
    lower = target
    for _ in range(5):
        lower = isqrt(lower)
    return lower + (lower**32 < target)


@cache
def prime_density(bit):
    return up(1001 * Q, 690 * bit)


@cache
def rectangle_price(a, p, t, rho, tau):
    """D6 in units sqrt(X)/Q, using the half-radius constants."""
    e = p + t
    diagonal = up(255 * power_32(32 * e - 16 * p - 4 * a), 100)
    positive = up(66 * power_32(32 * e - 16 * t - 3 * a), 10)
    negative = up(2782 * power_32(32 * e - 5 * a), 100)
    density_root = upper_root(rho)
    modes = diagonal + multiply(density_root, positive) + multiply(upper_root(density_root), negative)
    return multiply(upper_root(multiply(rho, tau)), modes)

def analytic_refunds(a, z, y, cumulative, models, weighted_pair=False):
    result = {}
    norm = up(248 * Q * z, 400)
    for p in range(z // 4, (TOP + 3) // 4):
        u, v = max(z, 4 * p), min(4 * p + 4, TOP)
        mass_p = cumulative[v] - cumulative[u]
        rho = prime_density(p)
        for q in range(p + 1, (y + 3) // 4):
            t = min(4 * q + 4, y)
            refund = a + 1 - y - v - t
            if refund <= 0:
                break
            mass_q = cumulative[t] - cumulative[4 * q]
            model_mass = mass_p * mass_q * z * NORMAL // (Q * v * (NORMAL + 65))
            tau = prime_density(q)
            best = 0
            level_stop = min(1801, 4 * ((66 * a) // 400 - p - q))
            for level in range(up(v, 8) * 8, level_stop, 8):
                error = models[v][level]
                if error >= Q:
                    continue
                mass = model_mass * (Q - error) // Q
                if mass <= best:
                    continue
                bit = q + level // 4 + 1
                price = min(rectangle_price(a, p, bit, rho, tau),
                            rectangle_price(a, bit, p, tau, rho))
                if weighted_pair:
                    price = up(4 * price, 5)
                cost = 8 * multiply(norm, price)
                if cost >= model_mass:
                    break
                best = max(best, mass - cost)
            credit = best * refund // y
            if credit > 0:
                result[p, q] = credit
    return result


def physical_refunds(words, cumulative, first, offset, j, z, y, ratio=(NORMAL, NORMAL + 65)):
    """Group the original unit rectangles by their two binary prime bits."""
    cap = (WIDTH - 1 - offset) // 4
    ratio_numerator, ratio_denominator = ratio
    credits = {}
    for v in range(z + 1, TOP + 1):
        lane = (2 * (v - first) + 1) * WIDTH + offset
        mass_p = cumulative[v] - cumulative[v - 1]
        for t in range(v, min(cap - v, j - y - v - 1) + 1):
            error = words[lane + 4 * (v + t)]
            if error >= Q:
                continue
            diagonal = v == t
            mass_q = cumulative[t] - cumulative[t - 1]
            if diagonal:
                max_reciprocal = up(Q, 1 << ((v - 1) // 4))
                mass_q = max(0, mass_q - max_reciprocal)
            numerator = mass_p * mass_q * (Q - error) * z * ratio_numerator * (j - y - v - t)
            denominator = Q**2 * v * ratio_denominator * y * (2 if diagonal else 1)
            key = (v - 1) // 4, (t - 1) // 4
            credits[key] = credits.get(key, 0) + numerator // denominator
    return credits


def read_choices(work, source):
    marks = {}
    selected = {}
    for line in CHOICES.read_text().splitlines():
        a, anchor, z, y, *levels = map(int, line.split())
        key = anchor, z, y
        if a in selected or (key in marks and marks[key] != levels):
            raise ValueError(f'duplicate conflicting choice at {a}')
        selected[a] = key
        marks[key] = levels
    mark_input = work / 'marks.txt'
    with mark_input.open('w') as stream:
        for key in sorted(marks, key=lambda row: (row[1], row[0], row[2])):
            print(*key, *marks[key], file=stream)
    bounds = {row[:3]: row[3] for row in read_bins(work, source, mark_input)}
    return selected, bounds


def read_pair_models(work, source):
    """Build the lower model from the unpatched journal supplement."""
    compiler = os.environ.get('CXX', 'c++')
    pair_model = work / 'dyadic_pair_model'
    subprocess.run([compiler, '-std=c++20', '-O3', '-I', source,
                    PROJECT / 'dyadic_pair_model.cpp', '-o', pair_model], check=True)
    output = subprocess.check_output([pair_model], text=True)
    return {v: errors for v, *errors in (map(int, line.split()) for line in output.splitlines())}


def replay_rows(work, source, models, selected, bounds, start, end, weighted_pair=False):
    if sorted(selected) != list(range(start, end)):
        raise ValueError('incomplete quarter-score choices')
    first = min(z for _, z, _ in selected.values())
    lane_path = write_lanes(work, MASTER, WIDTH, first, TOP)
    terminal = runpy.run_path(str(source / 'terminal.py'))
    lower, weighted = terminal['lower'], terminal['weighted']
    cumulative = [0]
    for v in range(1, WIDTH // 4 + 1):
        cumulative.append(cumulative[-1] + lower(v))

    minimum = Q, -1
    with lane_path.open('rb') as stream, mmap.mmap(stream.fileno(), 0, access=mmap.ACCESS_READ) as data:
        if len(data) != (TOP - first + 1) * 2 * WIDTH * 8:
            raise ValueError('unexpected cofactor table size')
        with memoryview(data).cast('Q') as words:
            for a in range(start, end):
                anchor, z, y = selected[a]
                j = a + 1
                offset = 2 * (MASTER - a) + 16
                if not 212 <= z < TOP or not 0 <= a - anchor <= 16 or not 2 * y <= j < 3 * y or j > z + 2 * y:
                    raise ValueError(f'inadmissible row at {a}')
                if not 0 <= offset < offset + 4 * y < WIDTH:
                    raise ValueError(f'invalid cofactor addresses at {a}')
                lane = 2 * (z - first) * WIDTH + offset
                rough = Q - words[lane + WIDTH]
                if not 0 <= rough <= Q:
                    raise ValueError(f'invalid rough mass at {a}')
                decay = quarter_decay(a - anchor)
                debit = 0
                for i, (model, error) in enumerate(bounds[anchor, z, y], z // 4):
                    lo, hi = max(z, 4 * i), min(y, 4 * i + 4)
                    direct = sum(multiply(weighted(v, y), Q + words[lane + 4 * v])
                                 for v in range(lo + 1, hi + 1))
                    debit += min(model + multiply(error, decay), direct)
                physical = physical_refunds(words, cumulative, first, offset, j, z, y)
                analytic = analytic_refunds(a, z, y, cumulative, models, weighted_pair=weighted_pair)
                for key, credit in analytic.items():
                    physical[key] = max(physical.get(key, 0), credit)
                rectangle_price.cache_clear()
                refund = sum(physical.values())
                gross = rough * (Q * (3 * y - j) // y) // Q
                margin = gross - debit - 1 + refund
                if margin <= 0:
                    raise ValueError(f'nonpositive D9 numerator {margin} at quarter-score {a}')
                minimum = min(minimum, (margin, a))
    return minimum


def replay(work, archive):
    source = build_programs(work, archive, ('wheel_corners', 'cofactors'))
    models = read_pair_models(work, source)
    selected, bounds = read_choices(work, source)
    margin, score = replay_rows(work, source, models, selected, bounds, START, END)
    if (margin, score) != (10391133, 2301):
        raise ValueError(f'unexpected minimum {(margin, score)}')
    print(f'Both halves certified for all {END - START} quarter-score cells in [{START}, {END}).')
    print(f'Least D9 numerator {margin} at quarter-score {score}.')


if __name__ == '__main__':
    if len(sys.argv) > 2:
        sys.exit(f'usage: {sys.argv[0]} [numerical-verification.tar.gz]')
    if sys.byteorder != 'little':
        sys.exit('the journal replay requires a little-endian machine')
    archive = Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else ARCHIVE
    with TemporaryDirectory(prefix='oppermann-d9-pair-') as work:
        replay(Path(work), archive)
