#!/usr/bin/env python3
"""Reprice a compact D9 band with the shared prime and squarefree lag factors."""

import argparse
from fractions import Fraction
from functools import cache, partial
from pathlib import Path
import sys

PROJECT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROJECT))

from check_d9_compact_band import replay
from check_second_d9_weighted_cells import fraction, rectangle
from scripts.select_d9_shared_profiles import select


# These are the support choices and denominator bounds checked by BrunLagFactors.
POSITIVE_SUPPORT = (
    0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 6, 6, 7,
    7, 7, 8, 8, 9, 9, 10, 10, 10, 10, 10, 10, 10, 13, 13, 14, 14, 15, 15, 16, 16,
)
NEGATIVE_SUPPORT = (
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 4, 4, 4, 4, 5,
    5, 6, 6, 6, 6, 7, 7, 8, 8, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10,
)
DENOMINATOR_MILLI = (1000, 2000, 2500, 3416, 4141, 4765, 5450, 6172, 6878, 7577, 8265)


def prime_factor(lag, negative):
    support = NEGATIVE_SUPPORT if negative else POSITIVE_SUPPORT
    d = support[lag] if lag < len(support) else max(0, lag//2-lag.bit_length())
    if d == 0:
        return Fraction(2, 3 if negative else 15)
    alpha = Fraction(100, 69*d)
    if d < len(DENOMINATOR_MILLI):
        alpha = min(alpha, Fraction(1000, DENOMINATOR_MILLI[d]))
    if negative:
        return Fraction(4, 3)*alpha + Fraction(2, 1 << (lag//2-d))
    return Fraction(4, 15)*alpha + Fraction(385, 1000*(1 << (lag-2*d)))


@cache
def lag_words(method, lag):
    if method == 4:
        values = [prime_factor(lag, False), prime_factor(lag, True)]
    else:
        density = Fraction(622, 1000)
        positive = Fraction(4, 15)
        negative = Fraction(4, 3)
        values = [
            min(positive, density*positive + Fraction(32*385, 1000*(1 << lag))),
            min(negative, density*negative + Fraction(32, 1 << (lag//2))),
        ]
    return tuple(fraction(value.numerator, value.denominator) for value in values)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--height', type=int, required=True)
    parser.add_argument('--span', type=int, required=True)
    parser.add_argument('--cutoff', type=int, required=True)
    parser.add_argument('--trim', type=int, required=True)
    parser.add_argument('--analytic-mark-end', type=int, required=True)
    parser.add_argument('--tight-prime-norm', action='store_true')
    parser.add_argument('--separate-d7-modes', action='store_true')
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument('--plan', type=Path)
    source.add_argument('--parents', type=Path, nargs='+')
    weighting = parser.add_mutually_exclusive_group()
    weighting.add_argument('--endpoint-weights', type=int, nargs=4, default=(4, 1, 2, 8))
    weighting.add_argument('--balance-endpoints', action='store_true')
    args = parser.parse_args()
    if args.span < 4:
        parser.error('each parity must contain at least two height scores')
    if min(args.endpoint_weights) < 0 or not sum(args.endpoint_weights):
        parser.error('use nonnegative endpoint weights with positive sum')
    price = partial(rectangle, d7_density=lag_words, tight_prime_norm=args.tight_prime_norm,
                    separate_d7_modes=args.separate_d7_modes)
    if args.parents:
        plan = args.output/'plan'
        select(plan, args.height, args.span, args.cutoff, args.trim, args.analytic_mark_end,
               args.parents, None if args.balance_endpoints else args.endpoint_weights, rectangle_bound=price)
    else:
        plan = args.plan
    replay(args.output, args.height, args.span, args.cutoff, args.trim, plan, True,
           analytic_end=args.analytic_mark_end, rectangle_bound=price)


if __name__ == '__main__':
    main()
