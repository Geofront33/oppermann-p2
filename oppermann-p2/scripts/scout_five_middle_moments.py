#!/usr/bin/env python3
"""Price the four-row shared middle with one set of moments and variations."""

import argparse
from fractions import Fraction
from itertools import pairwise
from struct import iter_unpack

from gen_five_receipt_arithmetic import FIRST_SCORE, FIVE, band, read_bank
from check_joint_implicit_band import rounded_up
from gen_five_tail_moments import SCALE
from gen_joint_implicit_centered import centered_term


FIRST_ROW = 39
PAST_ROW = 43
MIDDLE_ADDRESS = 11378
TAIL_ADDRESS = 15474
SCORE_OFFSET = 33537
PRECISION = 10**12


def read_words(path):
    return [word for (word,) in iter_unpack("<Q", path.read_bytes())]

def extract_head(shared, row, first_score, middle_word, height, final=False):
    count = first_score - FIRST_SCORE
    offset = sum(band(i)[1] - 416 - FIRST_SCORE for i in range(row))
    with (FIVE / "candidate-packed-fees.bin").open("rb") as tape:
        tape.seek(8*offset)
        raw = tape.read(8*count)
    if len(raw) != 8*count:
        raise ValueError(f"short head fee tape at row {row}")
    original = [word for (word,) in iter_unpack("<Q", raw)]
    low = sum(rounded_up(price*mass, 2**70)
              for price, mass in zip(original[:1152], read_bank("low"), strict=True))
    medium = sum(rounded_up(max(original[j:j+4])*mass, 2**70)
                 for j, mass in zip(range(1152, 1536, 4), read_bank("medium"), strict=True))
    centered = [centered_term(k, a, b) for k, (a, b) in enumerate(
        pairwise(original[1536:] + [rounded_up(middle_word, height)]), 3200)]
    if final:
        (shared / f"row{row}-head.bin").write_bytes(raw)
        (shared / f"row{row}-head-chunks.txt").write_text(
            " ".join(str(sum(centered[j:j+256])) for j in range(0, len(centered), 256)) + "\n")
    return low, medium, sum(centered)


def ticks(score):
    if score < 3584:
        return 50_000_000
    return min(66_000_000, 21_100_000 + rounded_up(4 * 69315 * score * PRECISION,
                                                 1280000000 * 2**(score // 256)))


def ceil_fraction(value):
    return rounded_up(value.numerator, value.denominator)


def moments(values, first_score, shifts):
    scores = range(first_score, first_score + len(values) - 1)
    pairs = list(pairwise(values))
    columns = []
    for power in range(1, 10):
        contributions = (Fraction(ceiling*SCALE, score**power)
                         for (ceiling, _), score in zip(pairs, scores, strict=True))
        rounder = ceil_fraction if power % 2 else int
        columns.append(list(map(rounder, contributions)))
    columns.append([max(0, a - b) * max(ticks(score + shift + 1) for shift in shifts)
                    for (a, b), score in zip(pairs, scores, strict=True)])
    columns.append([max(0, b - a) for a, b in pairs])
    return columns


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-words", action="store_true")
    args = parser.parse_args()
    shared = FIVE / "shared-middle"
    tail = FIVE / "shared-tail"
    middle = read_words(shared / "rows39-through42-ceilings.bin")
    wide_tail = read_words(tail / "span16-ceilings.bin")
    first_left = band(FIRST_ROW)[0]
    first_score = MIDDLE_ADDRESS + first_left - SCORE_OFFSET
    shifts = [band(row)[0] - first_left for row in range(FIRST_ROW, PAST_ROW)]
    columns = moments(middle + wide_tail[:1], first_score, shifts)
    totals = [sum(column) for column in columns]
    terms, fall, rise = totals[:9], totals[9], totals[10]
    if args.write_words:
        (shared / "rows39-through42-moments.txt").write_text(
            "".join(f"{total}\n" for total in totals))
        (shared / "rows39-through42-moment-chunks.txt").write_text(
            "".join(" ".join(str(sum(column[j:j+256])) for j in range(0, len(column), 256)) + "\n"
                    for column in columns))
    tail_terms = [int(word) for word in (tail / "span16-totals.txt").read_text().split()]
    trials = [tuple(map(int, row.split())) for row in
              (shared / "bands-4096.tsv").read_text().splitlines()[1:2]]
    min_exact_margin = trials[0][-1]
    print("row\tlow\tmedium\tcentered_head\tmiddle_bound\ttail_bound\tdebit_bound\tsafe_margin")
    for row, shift in zip(range(FIRST_ROW, PAST_ROW), shifts, strict=True):
        left, right = band(row)
        height = right - 416
        adjusted = [rounded_up(value, height) for value in middle + wide_tail]
        middle_exact = sum(centered_term(k, a, b) for k, (a, b) in
                           enumerate(pairwise(adjusted[:len(middle) + 1]), first_score + shift))
        middle_poly = sum(coefficient * (-shift)**index for index, coefficient in enumerate(terms))
        middle_bound = ceil_fraction(Fraction(middle_poly, SCALE*height) + Fraction(fall, height*PRECISION)
                                     + Fraction(rise, height*12001) + 6*len(middle))
        start_tail = TAIL_ADDRESS + left - SCORE_OFFSET
        tail_shift = start_tail - 7921
        tail_exact = sum(centered_term(k, a, b) for k, (a, b) in
                         enumerate(pairwise(adjusted[len(middle):] + [0]), start_tail))
        tail_poly = sum(coefficient * (-tail_shift)**index
                        for index, coefficient in enumerate(tail_terms[:9]))
        tail_bound = ceil_fraction(Fraction(tail_poly, SCALE*height)
                                   + Fraction(tail_terms[9]*21107000, height*PRECISION)
                                   + Fraction(tail_terms[10], height*12001) + 6*len(wide_tail))
        middle_extra, tail_extra = middle_bound - middle_exact, tail_bound - tail_exact
        safe_margin = min_exact_margin - middle_extra - tail_extra
        if min(middle_extra, tail_extra) < 0 or safe_margin <= 0:
            raise ValueError(f"invalid shared fee bounds at row {row}")
        low, medium, centered = extract_head(shared, row, first_score + shift, middle[0],
                                             height, final=args.write_words)
        print(row, low, medium, centered, middle_bound, tail_bound,
              low + medium + centered + middle_bound + tail_bound, safe_margin, sep="\t")


if __name__ == "__main__":
    main()
