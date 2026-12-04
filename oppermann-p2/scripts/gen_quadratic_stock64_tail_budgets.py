#!/usr/bin/env python3
"""Emit shared moment checkpoints and candidate debit caps for stock64."""

import argparse
from fractions import Fraction
from pathlib import Path
from struct import Struct

from check_quadratic_compressed_shared import MOMENT_SCALE, PRECISION, TICKS, moment_price, suffix_moments
from gen_joint_implicit_centered import rounded_up
from gen_quadratic_rebate800_wide_head import ARCHIVE


STOCK = ARCHIVE / "affine-path-scout/stock64"
ANCHORS = (29504, 30398)
RECORD = Struct("<HHqq")


def prefix(suffix, origin, stop):
    return tuple(a - b for a, b in zip(suffix[origin], suffix[stop], strict=True))


def tail_charge(fees, cut, following=0):
    total = 0
    for i in range(len(fees) - 1, -1, -1):
        k = cut + i
        fee = fees[i]
        tick = min(66_000_000, 21_100_000 + rounded_up(
            4 * 69315 * (k + 1) * PRECISION, 1_280_000_000 << ((k + 1) // 256)))
        total += rounded_up(fee * (6 * k * k - 3 * k + 2), 6 * k**3)
        total += rounded_up(max(0, fee - following) * tick, PRECISION)
        total += rounded_up(max(0, following - fee), 44000)
        following = fee
    return total


def frontier_caps(stock, rows, cut, stop, query_start, intercept, slope):
    caps = []
    for lo, hi, *_ in rows:
        first = 33537 - lo + cut - query_start
        last = 33537 - lo + stop - query_start
        fees = [
            rounded_up(intercept[p] + (hi - lo) * slope[p], hi - 400)
            for p in range(first, last + 1)
        ]
        caps.append((lo, hi, tail_charge(fees[:-1], cut, fees[-1])))
    (stock / "tail-frontier.tsv").write_text(
        "".join("\t".join(map(str, entry)) + "\n" for entry in caps)
    )


def generate(stock, frontier_stop=None):
    levels = (stock / "stage-levels.bin").read_bytes()
    stage_count, = Struct("<I").unpack_from(levels)
    if not stage_count or len(levels) != 4 + 2 * stage_count:
        raise ValueError("invalid physical stage levels")
    cut = max(8193, int.from_bytes(levels[-2:], "little"))
    data = (stock / "common-tail.bin").read_bytes()
    query_start, query_stop = Struct("<HH").unpack_from(data)
    lines = list(RECORD.iter_unpack(data[4:]))
    if not query_start < query_stop or len(lines) != query_stop - query_start:
        raise ValueError("unexpected stock64 tail dimensions")
    slope = [hard for _, _, hard, _ in lines]
    intercept = [mark + offset * hard for _, offset, hard, mark in lines]
    if min(slope) < 0 or min(intercept) < 0:
        raise ValueError("the affine tail must be nonnegative in both coefficients")

    rows = [tuple(map(int, line.split())) for line in (stock / "cover99.tsv").read_text().splitlines()]
    if len(rows) != 99:
        raise ValueError("unexpected stock64 row count")
    if frontier_stop is not None:
        if not cut < frontier_stop < min(hi - 400 for _, hi, *_ in rows):
            raise ValueError("the frontier must end within every row")
        frontier_caps(stock, rows, cut, frontier_stop, query_start, intercept, slope)
    banks = [[], []]
    for index, (lo, hi, gross, square, debit, margin) in enumerate(rows):
        left = 33537 - lo + cut - query_start
        right = 33137 + hi - lo - query_start
        if not 0 <= left < right <= len(lines) or debit + square + margin != gross:
            raise ValueError(f"inconsistent stock64 row {index}")
        banks[int(lo >= ANCHORS[1])].append((index, left, right, lo, hi, debit, margin))

    checkpoints = []
    budgets = {}
    for bank, (anchor, work) in enumerate(zip(ANCHORS, banks, strict=True)):
        origin = min(item[1] for item in work)
        finish = max(item[2] for item in work)
        points = sorted(set(range(origin, finish, 128)) | {p for item in work for p in item[1:3]})
        slots = {p: i for i, p in enumerate(points)}
        base = query_start + anchor - 33537
        a = suffix_moments(intercept, base)
        h = suffix_moments(slope, base)
        checkpoints.extend((bank, p, *prefix(a, origin, p), *prefix(h, origin, p)) for p in points)
        for index, left, right, lo, hi, debit, margin in work:
            span = hi - lo
            height = hi - 400
            count = right - left
            shift = lo - anchor
            first = base + left
            if first + shift != cut or cut + count != height:
                raise ValueError(f"inconsistent shift in row {index}")
            lower = prefix(a, left, right)
            harder = prefix(h, left, right)
            principal = moment_price(a, left, right, shift, base) + span * moment_price(h, left, right, shift, base)
            second = lower[1] + span * harder[1]
            variation = lower[-1] + span * harder[-1]
            principal -= Fraction(4999, 10000) * Fraction(first, first + shift)**2 * Fraction(second, MOMENT_SCALE)
            initial = intercept[left] + span * slope[left]
            price = (principal + Fraction((initial + variation) * TICKS, PRECISION)
                     + Fraction(variation, 12001)) / height
            rounding = Fraction(count, first) + Fraction(count * TICKS, PRECISION) + Fraction(count, 12001)
            if rounding > 6:
                raise ValueError(f"rounding allowance too small in row {index}")
            limit = rounded_up(price.numerator, price.denominator) + 3 * count + 6
            fees = [rounded_up(intercept[p] + span * slope[p], height) for p in range(left, right)]
            exact = tail_charge(fees, cut)
            reserve = margin + exact - limit
            if not exact <= limit or reserve <= 0:
                raise ValueError(f"nonpositive budget in row {index}: {reserve}")
            budgets[index] = slots[left], slots[right], limit, debit - exact, reserve

    for name, table in (("tail-moments.tsv", checkpoints),
                        ("tail-budgets.tsv", [budgets[i] for i in range(len(rows))])):
        (stock / name).write_text("".join("\t".join(map(str, entry)) + "\n" for entry in table))
    print(f"{len(checkpoints)} shared moment checkpoints across 2 anchors, minimum reserve "
          f"{min(item[-1] for item in budgets.values()):,}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, default=STOCK)
    parser.add_argument("--frontier-stop", type=int, help="export the debit from the cut up to this score")
    args = parser.parse_args()
    generate(args.stock, args.frontier_stop)
