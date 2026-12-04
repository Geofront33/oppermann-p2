#!/usr/bin/env python3
"""Reprice the compressed bridge from one relative tape and two moment panels."""

import argparse
from array import array
from fractions import Fraction
from pathlib import Path
from sys import byteorder

from gen_joint_implicit_centered import centered_term, rounded_up


FIRST, LAST, WIDTH = 29504, 31168, 4
TAIL_START, TAPE_BASE, TAPE_LENGTH = 8193, 6533, 22503
MOMENT_SCALE, PRECISION, TICKS = 10**18, 10**12, 21_100_500


def read_words(path):
    words = array("q")
    words.frombytes(path.read_bytes())
    if byteorder != "little":
        words.byteswap()
    return words


def suffix_moments(raw, base=TAPE_BASE):
    moments = [(0, 0, 0, 0, 0)] * (len(raw) + 1)
    following = 0
    for j in range(len(raw) - 1, -1, -1):
        x = base + j
        numerator = raw[j] * MOMENT_SCALE
        first, second, third, fourth, variation = moments[j + 1]
        moments[j] = (first + rounded_up(numerator, x), second + numerator // x**2,
                      third + rounded_up(numerator, x**3), fourth + numerator // x**4,
                      variation + max(0, following - raw[j]))
        following = raw[j]
    return moments


def moment_price(moments, start, stop, shift, base=TAPE_BASE):
    first, second, third, fourth, _ = (low - high for low, high in zip(moments[start], moments[stop]))
    left, right = base + start, base + stop - 1
    secant = (left * right + shift * (left + right)) * third - shift * left * right * fourth
    return (Fraction(first - shift * second, MOMENT_SCALE)
            + Fraction(shift**2 * secant, MOMENT_SCALE * (left + shift) * (right + shift)))


def old_endpoint(amount, k):
    return rounded_up(amount * (100000 * 128)**3, 5 * (69314 * k)**3)


def row_charges(fees, y, old_cost):
    old = old_endpoint(fees[3200 - 1600], 3200)
    early, tail = 0, 0
    for k in range(3200, y):
        fee = fees[k - 1600]
        following = fees[k + 1 - 1600] if k + 1 < y else 0
        old += rounded_up(fee * (6*k*k - 3*k + 2), 6*k**3) + old_endpoint(abs(fee - following), k + 1)
        debit = centered_term(k, fee, following)
        if k < TAIL_START:
            early += debit
        else:
            tail += debit
    low_and_middle = old_cost - old
    if low_and_middle <= 0:
        raise ValueError("reconstructed low and middle fees must be positive")
    return low_and_middle, early, tail


def reprice(witness, cut, first=FIRST, last=LAST, width=WIDTH, principal_correction=False):
    base = TAIL_START - (last-width-first)
    length = last - 472 - TAIL_START
    raw = read_words(witness / "shared-compressed-tail.bin")
    fees = read_words(witness / "compressed-fees.bin")
    if len(raw) != length or min(raw) < 0:
        raise ValueError("unexpected shared tail shape")
    moments = suffix_moments(raw, base)
    basis = [tuple(map(int, line.split()[1:])) for line in (witness / "budgets.log").read_text().splitlines()
             if line.startswith("basis ")]
    if [lo for lo, _, _, _ in basis] != list(range(first, last, width)):
        raise ValueError("row ledgers do not cover the entire bridge")
    if not last-width-first < cut < length:
        raise ValueError("the panel cut must lie inside every row's shared relative tail")
    tick_max = max(21_100_000 + rounded_up(4*69315*k*PRECISION, 1_280_000_000 << (k//256))
                   for k in range(TAIL_START+1, last-472+1))
    if tick_max > TICKS:
        raise ValueError("the centered variation allowance is too small")

    out, position = [], 0
    for lo, gross, square, old_cost in basis:
        hi = lo + width
        y = hi - 472
        row_fees = fees[position:position + y - 1600]
        position += len(row_fees)
        start, shift = last - width - lo, lo - first
        count = length - start
        if row_fees[TAIL_START - 1600:] != array("q", (rounded_up(word, y) for word in raw[start:])):
            raise ValueError(f"the raw tail does not reproduce the fees of row {lo}")
        low_and_middle, early, actual = row_charges(row_fees, y, old_cost)
        variation = moments[start][-1]
        variation_price = Fraction((raw[start] + variation) * TICKS, PRECISION) + Fraction(variation, 12001)
        principal = moment_price(moments, start, cut, shift, base) + moment_price(moments, cut, length, shift, base)
        if principal_correction:
            origin = base + start
            # The logarithmic increment saves at least 0.4999/k² for k >= 8193.
            second = Fraction(moments[start][1], MOMENT_SCALE)
            principal -= Fraction(4999, 10000) * Fraction(origin, origin+shift)**2 * second
        price = (principal + variation_price) / y
        rounding = Fraction(count, base + start) + Fraction(count * TICKS, PRECISION) + Fraction(count, 12001)
        if rounding > 6:
            raise ValueError("the uniform rounding allowance is too small")
        common = rounded_up(price.numerator, price.denominator) + 3*count + 6
        if common < actual:
            raise ValueError(f"the shared estimate is below the centered tail charge of row {lo}")
        net = gross - square - low_and_middle - early - common
        out.append((lo, hi, gross, square, low_and_middle, early, actual, common, net))
    if position != len(fees):
        raise ValueError("unexpected extra price words")
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path, help="directory from --emit-compressed-prices")
    parser.add_argument("--cut", type=int, default=10000, help="first baseline score in the second moment panel")
    parser.add_argument("--score-range", type=int, nargs=3, default=(FIRST,LAST,WIDTH),
                        metavar=("FIRST", "LAST", "WIDTH"), help="closed score range and its row width")
    parser.add_argument("--principal-correction", action="store_true",
                        help="reuse the directed second moment for the quadratic term of the log increment")
    parser.add_argument("--output", type=Path, help="write the repriced row ledgers")
    args = parser.parse_args()
    first, last, width = args.score_range
    if not FIRST <= first < last <= 31552 or width not in (1,2,4) or (last-first) % width:
        parser.error("use an aligned nonempty score range inside [29504, 31552] and row width 1, 2 or 4")
    rows = reprice(args.witness, args.cut - (TAIL_START-(last-width-first)), first, last, width,
                   args.principal_correction)
    lo, hi, *_, minimum = min(rows, key=lambda row: row[-1])
    print(f"{len(rows)} rows, panel cut {args.cut}, minimum {minimum} at [{lo}, {hi}].")
    if args.output is not None:
        args.output.write_text("".join("\t".join(map(str, row)) + "\n" for row in rows))
    if minimum <= 0:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
