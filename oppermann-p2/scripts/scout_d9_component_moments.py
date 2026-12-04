#!/usr/bin/env python3
"""Propose directed integer D9 charges using common support moments."""
import argparse
from collections import Counter, defaultdict
from functools import cache
from math import isqrt, sqrt
from pathlib import Path
import re

PROJECT = Path(__file__).resolve().parents[1]

from gen_d9_coarse_band import rectangle_quote
from gen_terminal_1837_spatial import Q, exponents, fraction, power_word, product, root_word, upper_div
from scout_d9_geometric_runs import run_price


def sqrt_ceiling(radicand, denominator=1):
    value = isqrt(radicand // denominator)
    return value + (value * value * denominator < radicand)


class Inputs:
    def __init__(self, name, profiles):
        text = (PROJECT / f'OppermannP2/Analytic/D9CoarseLevels{name}.lean').read_text()
        self.name = name
        self.H, self.Z, self.Y = map(int, re.search('⟨([0-9]+),([0-9]+),([0-9]+)⟩', text).groups())
        self.levels = list(map(int, re.search(r'#\[([0-9, ]+)\]', text).group(1).split(', ')))
        self.profiles = {
            k: list(map(int, (profiles / f'Width2304Cutoff{self.Z}Channel{k-2}.txt').read_text().splitlines()))
            for k in range(3, 16)
        }
        self.receipts = defaultdict(list)
        for line in (PROJECT / f'data/d9-coarse-{name}.runs.tsv').read_text().splitlines():
            i, r, width, mode, shift, end, debit, *roots = map(int, line.split())
            self.receipts[i].append((r, width, mode, shift, end, debit))
        self.normalization = fraction(248 * self.Z, 400)

    def round_marked(self, i, value):
        weight = fraction(self.Y - max(self.Z, 4 * i), self.Y)
        return product(weight, product(self.normalization, value))

    def rows(self):
        for i, j in enumerate(self.levels, self.Z // 4):
            yield i, j, (j + 3) // 4, self.receipts[i]

    @cache
    def density(self, levels, channel):
        return min(SQUAREFREE, max(self.profiles[channel][j] for j in levels))

    @cache
    def moments(self, levels, left, right):
        ds = [self.density(levels, k) for k in range(left, right + 1)]
        sr = [root_word(d) for d in ds]
        c4 = [product(u, root_word(u)) for u in sr]

        def aggregate(exponent, vector):
            return sum(product(x, power_word(-exponent * d, 4)) for d, x in enumerate(vector))

        return [aggregate(t, sr) for t in range(9)], aggregate(4, ds), aggregate(4, c4)


SQUAREFREE = fraction(623, 1000)
DECAY_A_ORDINARY = root_word(fraction(4, 15))
DECAY_B_ORDINARY = root_word(fraction(4, 3))


@cache
def prime_lag_roots(shift):
    a = min(fraction(4, 15), upper_div(min(fraction(200, 69 * shift), Q) * 385, 1000))
    b = min(fraction(4, 3), power_word(-shift, 8) + fraction(1600, 207 * shift))
    return root_word(a), root_word(b)


def terminal_quote(ins, i, q, l, r, moments, shifts):
    left, right = q - r, q - l
    m, density_1, density_3q = moments
    root_rho = root_word(fraction(1001, 690 * i))
    quarter_rho = root_word(root_rho)
    candidates = []
    for mode in [1, 2, 3, 4]:
        p, t = (i, right) if mode in (2, 4) else (right, i)
        limit = left if mode == 3 else p
        choices = [p] if mode < 3 else {
            b
            for b in [*range(1, limit + 1, 12), *shifts[mode],
                      *(s + v for s in shifts[mode] for v in (-6, -3, 3, 6))]
            if 1 <= b <= limit
        }
        for b in choices:
            u, v, w = exponents(4 * ins.H, p, t, b)
            x = upper_div(255 * power_word(u, 8), 100)
            y, z = power_word(v, 32), power_word(w, 32)
            eta = None
            if mode == 1:
                word = product(root_rho, product(x, m[2])
                    + product(upper_div(66 * y, 10), density_1)
                    + product(upper_div(2782 * z, 100), density_3q))
            elif mode == 2:
                word = product(root_rho, product(x, m[4])
                    + product(product(upper_div(66 * y, 10), root_rho), m[2])
                    + product(product(upper_div(2782 * z, 100), quarter_rho), m[4]))
            else:
                a, c = prime_lag_roots(b) if mode == 4 else (DECAY_A_ORDINARY, DECAY_B_ORDINARY)
                y, z = upper_div(972 * product(a, y), 100), upper_div(2620 * product(c, z), 100)
                length = root_word(Q + power_word(b - limit, 1))
                slopes = (4, 3, 5) if mode == 3 else (4, 2, 4)
                eta_words = (3, 4, 5) if mode == 3 else (2, 3, 4)
                squared, eta = min(
                    (m[e] * sum(p * p * m[2 * s - e] for p, s in zip((x, y, z), slopes)), e)
                    for e in eta_words
                )
                word = product(root_rho, product(length, sqrt_ceiling(squared, Q * Q)))
            candidates.append((word, mode, b, eta))
    return min(candidates)


@cache
def real_dyadic(num, den):
    return 2.0 ** (num / den)


def approx_prefix(H, i, r, mode, shift, density):
    rho = 1001 / (690 * i)
    rect = i + r
    if mode == 0:
        a = 8 * rect - 4 * H
        return rho * density * min(real_dyadic(a, 8), (200 / 99) * real_dyadic(a, 4))
    p, t = (i, r) if mode in (2, 4) else (r, i)
    u, v, w = exponents(4 * H, p, t, p if mode < 3 else shift)
    a, b, c = 2.55 * real_dyadic(u, 8), real_dyadic(v, 32), real_dyadic(w, 32)
    if mode < 3:
        factor = rho if mode == 2 else density
        return sqrt(rho * density) * (a + 6.6 * sqrt(factor) * b + 27.82 * factor ** .25 * c)
    alpha = min(4 / 15, 0.385 * min(1, 200 / (69 * shift)))
    beta = min(4 / 3, real_dyadic(-shift, 8) + 1600 / (207 * shift))
    diagonal = a
    positive = 9.72 * sqrt(alpha) * b
    negative = 26.2 * sqrt(beta) * c
    return sqrt(rho * density * (1 + real_dyadic(shift - p, 1)) *
                (diagonal * diagonal + positive * positive + negative * negative))


@cache
def prefix_quote(H, i, r, density):
    candidates = [(k, 0) for k in range(3)] + [(4, b) for b in range(1, i + 1, 3)]
    mode, shift = min(candidates, key=lambda pair: approx_prefix(H, i, r, *pair, density / Q))
    return mode, shift, rectangle_quote(mode, shift, i, r, 4 * H, density)[1]


def dense_price(ins, i, q, original, cap):
    first = min(q - 2, max(0, (ins.H - 1) // 2 + 1 - (i + 22)))
    dense = [row for row in original if row[2] != 5 and q - row[0] > 15]
    digit = None
    if cap:
        for r, width, mode, shift, end, debit in dense:
            right = r + width - 1
            density = SQUAREFREE if first >= 15 else Q
            shape, lag, word = prefix_quote(ins.H, i, right, density)
            if word > cap:
                break
            digit = (right, shape, lag, word)
    if digit is None:
        return first + sum(row[-1] for row in dense), len(dense)
    right, shape, lag, word = digit
    remaining = [row for row in dense if row[0] > right]
    cost = run_price(word, first, right, shape, lag)
    return first + cost + sum(row[-1] for row in remaining), len(remaining) + 1


def analyze(ins, geometry, bucket, dense_cap, exact_below, actual_levels):
    actual = set(ins.levels)
    buckets = defaultdict(list)
    for j in sorted(actual):
        key = (j, 1) if j < exact_below else (j // bucket * bucket, bucket)
        buckets[key].append(j)
    if not actual_levels:
        buckets = {key: range(*((key[0], key[0] + key[1]))) for key in buckets}
    old_total = 0
    total = 0
    dense_receipts = 0
    used_buckets = set()
    mode_counts = Counter()
    deltas = []
    for i, j, q, old in ins.rows():
        assert q - 15 >= 15
        dense, count = dense_price(ins, i, q, old, dense_cap)
        dense_receipts += count
        shifts = {m: {b for r, w, k, b, e, d in old if q - r <= 15 and k == m} for m in (3, 4)}
        word = dense
        key = (j, 1) if j < exact_below else (j // bucket * bucket, bucket)
        used_buckets.add(key)
        for l, r in geometry:
            t, mode, shift, eta = terminal_quote(ins, i, q, l, r, ins.moments(tuple(buckets[key]), l, r), shifts)
            word += t
            mode_counts[mode] += 1
        old_price = ins.round_marked(i, sum(x[-1] for x in old))
        new_price = ins.round_marked(i, word)
        old_total += old_price
        total += new_price
        deltas.append((new_price - old_price, i))
    print(ins.name, geometry, 'bucket', bucket, 'dense cap', dense_cap,
          'exact below', exact_below, 'actual', actual_levels, 'upper', total, 'increase', total - old_total, 'profiles', len(used_buckets),
          'receipts', len(ins.levels) + dense_receipts + sum(mode_counts.values()),
          'worst', sorted(deltas, reverse=True)[:2], 'modes', sorted(mode_counts.items()), flush=True)


def main():
    standard = {
        'one': [(3, 15)],
        'two': [(3, 8), (9, 15)],
        'three': [(3, 6), (7, 10), (11, 15)],
        'four': [(3, 5), (6, 8), (9, 11), (12, 15)],
        'altfour': [(3, 4), (5, 6), (7, 10), (11, 15)],
        'altfour2': [(3, 4), (5, 7), (8, 10), (11, 15)],
        'five': [(3, 4), (5, 6), (7, 9), (10, 12), (13, 15)],
        'altfive': [(3, 3), (4, 5), (6, 8), (9, 11), (12, 15)],
        'six': [(3, 4), (5, 6), (7, 8), (9, 10), (11, 12), (13, 15)],
        'altsix': [(3, 3), (4, 5), (6, 7), (8, 9), (10, 12), (13, 15)]
    }
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('anchor', type=int)
    parser.add_argument('--profiles', type=Path,
                        default=Path('/tmp/oppermann-coarse-profile-merged/CoarseProfileReplay'),
                        help="directory of exported certified Rosser profile columns")
    parser.add_argument('--partition', nargs='+', default=['two'], choices=standard)
    parser.add_argument('--bucket', type=int, nargs='+', default=[1])
    parser.add_argument('--dense-cap', type=int, default=0)
    parser.add_argument('--exact-below', type=int, nargs='+', default=[0])
    parser.add_argument('--actual-levels-only', action='store_true')
    args = parser.parse_args()
    if any(b <= 0 for b in args.bucket) or args.dense_cap < 0:
        parser.error("expected positive bucket widths and a nonnegative dense cap")
    model = Inputs(args.anchor, args.profiles)
    for n in args.partition:
        for b in args.bucket:
            for low in args.exact_below:
                analyze(model, standard[n], b, args.dense_cap, low, args.actual_levels_only)


if __name__ == '__main__':
    main()
