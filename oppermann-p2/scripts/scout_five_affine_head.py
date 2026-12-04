#!/usr/bin/env python3
"""Measure the exact losses from affine fee ceilings through a common score."""

import argparse
from itertools import pairwise
from pathlib import Path

from check_five_shared_receipts import row_receipts
from check_joint_implicit_band import rounded_up
from gen_five_affine_initial import affine_caps
from gen_five_receipt_arithmetic import FIRST_SCORE, read_bank
from gen_five_shared_batch import INITIAL_COUNT, initial_words
from gen_joint_implicit_centered import centered_term


def exact_debit(fees, low_mass, medium_mass):
    initial = sum(initial_words(fees, low_mass, medium_mass))
    centered = sum(centered_term(k, fee, after) for k, (fee, after) in
                   enumerate(pairwise(fees[INITIAL_COUNT:]), FIRST_SCORE + INITIAL_COUNT))
    return initial + centered


def read_margins(path):
    if path is None:
        return {}
    margins = {}
    for line in path.read_text().splitlines():
        words = line.split()
        if len(words) == 6 and words[0] == "row" and words[-2] == "margin":
            margins[int(words[1].removesuffix(":"))] = int(words[-1])
    return margins


def compare_rows(rows, common_address, through, margins):
    distance = len(rows) - 1
    count = through - FIRST_SCORE + 1
    head_lengths = [common_address + lo - 33537 - FIRST_SCORE + 1
                    for _, lo, _, _, _, _ in rows]
    if count > min(head_lengths):
        raise ValueError("the score window extends beyond a row's first shared middle address")
    low_mass, medium_mass = read_bank("low"), read_bank("medium")
    raw = [tuple(height*fee for fee in fees[:count]) for _, _, _, height, fees, _ in rows]
    bases, slopes, lifts, raw_failures = affine_caps(zip(*raw, strict=True), distance)
    uncorrected = [base - lift for base, lift in zip(bases, lifts, strict=True)]
    integer_failures = 0
    first_raw = first_integer = None
    stage_divergences = []
    corrected_losses = []
    uncorrected_losses = []
    for j, ((row, _, _, height, fees, stages), head_len) in enumerate(zip(rows, head_lengths, strict=True)):
        denominator = distance * height
        for k, (base, slope, exact) in enumerate(zip(uncorrected, slopes, raw[j], strict=True), FIRST_SCORE):
            gap = distance*exact - (base + j*slope)
            if gap > 0:
                at = (k, row, gap, denominator)
                first_raw = at if first_raw is None else min(first_raw, at)
            if gap >= denominator:
                integer_failures += 1
                at = (k, row, gap, denominator)
                first_integer = at if first_integer is None else min(first_integer, at)
        first_stage = next((k for k, (reference, actual) in enumerate(zip(rows[0][-1], stages), FIRST_SCORE)
                            if reference != actual), None)
        if first_stage is not None:
            stage_divergences.append((first_stage, row))
        original_debit = exact_debit(fees[:head_len], low_mass, medium_mass)
        for coefficients, report in ((bases, corrected_losses), (uncorrected, uncorrected_losses)):
            replaced = [rounded_up(base+j*slope, denominator) for base, slope in
                        zip(coefficients, slopes, strict=True)]
            replaced.extend(fees[count:head_len])
            report.append((exact_debit(replaced, low_mass, medium_mass) - original_debit, row))
    print(f"rows {rows[0][0]}–{rows[-1][0]}, scores {FIRST_SCORE}–{through}")
    print(f"uncorrected raw comparisons fail {raw_failures}, first (score,row,gap,scale) {first_raw}")
    print(f"uncorrected integer comparisons fail {integer_failures}, first {first_integer}")
    print(f"first mismatched archive stage (score,row) {min(stage_divergences, default=None)}")
    print(f"columns with zero lift {lifts.count(0)} of {count}, maximum lift {rounded_up(max(lifts), distance)}")
    print(f"maximum added debit and its row after raw correction {max(corrected_losses)}")
    if integer_failures == 0:
        print(f"maximum added debit and its row before raw correction {max(uncorrected_losses)}")
    if margins:
        smallest = min((margins[row]-loss, row, loss) for loss, row in corrected_losses)
        print(f"minimum corrected margin, its row and added debit {smallest}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first", type=int)
    parser.add_argument("past", type=int)
    parser.add_argument("--address", type=int, required=True)
    parser.add_argument("--through", type=int, required=True, help="last score replaced, inclusive")
    parser.add_argument("--margin-log", type=Path)
    args = parser.parse_args()
    if not 0 <= args.first < args.past <= 442 or args.past - args.first < 2:
        parser.error("choose at least two consecutive rows in the five-column range")
    if args.through < FIRST_SCORE + INITIAL_COUNT - 1:
        parser.error("the score window must include the full low and medium prefix")
    rows = list(row_receipts(range(args.first, args.past)))
    if len({hi-lo for _, lo, hi, *_ in rows}) != 1:
        parser.error("all rows must have the same width")
    compare_rows(rows, args.address, args.through, read_margins(args.margin_log))


if __name__ == "__main__":
    main()
