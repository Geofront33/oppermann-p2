#!/usr/bin/env python3
"""Price 416 compressed heads from the endpoints and corrections of two chords."""

import argparse
from array import array
import json
from pathlib import Path
from sys import byteorder

from check_quadratic_compressed_shared import read_words
from gen_joint_implicit_centered import centered_term, rounded_up


FIRST_SCORE, LAST_SCORE, ROW_WIDTH = 29504, 31168, 4
LOW, MIDDLE, CENTERED, SEAM = 1600, 2816, 3200, 8192
SIZE = SEAM + 1 - LOW
SCALE, ALLOWANCE = 2**70, 32576


def load_heads(source):
    fees = read_words(source)
    rows, position = [], 0
    for lower in range(FIRST_SCORE, LAST_SCORE, ROW_WIDTH):
        rows.append(fees[position:position + SIZE + 1])
        position += lower + ROW_WIDTH - 472 - LOW
    if position != len(fees):
        raise ValueError("fee tape has the wrong length")
    return rows


def prefix_cost(words, masses):
    low_count = MIDDLE - LOW
    middle_end = CENTERED - LOW
    low = sum(rounded_up(price*mass, SCALE)
              for price, mass in zip(words[:low_count], masses[:low_count], strict=True))
    middle = sum(rounded_up(max(words[j:j+4])*mass, SCALE) for j, mass in
                 zip(range(low_count, middle_end, 4), masses[low_count:], strict=True))
    return low + middle + sum(centered_term(k, words[k-LOW], words[k+1-LOW])
                              for k in range(CENTERED, SEAM))


def chord_quote(left, right, position, span):
    return rounded_up((span-position)*left+position*right, span)


def correction_table(rows, left, right):
    span = right-left
    return [max(0, max(rows[i][k] - chord_quote(rows[left][k], rows[right][k], i-left, span)
                       for i in range(left+1, right))) for k in range(SIZE)]


def replay(rows, masses, budgets, knots):
    anchor = [prefix_cost(rows[j], masses) for j in knots]
    corrections = [correction_table(rows, lo, hi) for lo, hi in zip(knots, knots[1:])]
    costs = [prefix_cost(words, masses) for words in corrections]
    receipt = []
    for panel, (left, right) in enumerate(zip(knots, knots[1:])):
        span = right-left
        for i in range(left, right+1):
            if i == left:
                prefix, final_price = anchor[panel], rows[i][SIZE-1]
            elif i == right:
                prefix, final_price = anchor[panel+1], rows[i][SIZE-1]
            else:
                prefix = chord_quote(anchor[panel], anchor[panel+1], i-left, span) + costs[panel] + ALLOWANCE
                final_price = (chord_quote(rows[left][SIZE-1], rows[right][SIZE-1], i-left, span)
                               + corrections[panel][SIZE-1])
            seam = centered_term(SEAM, final_price, rows[i][SIZE])
            lower, upper, gross, square, early, late, _, tail, _ = budgets[i]
            if lower != FIRST_SCORE + ROW_WIDTH*i:
                raise ValueError(f"row budget is out of order at {lower}")
            if i == left and panel:
                continue
            receipt.append((lower, upper, prefix, seam, tail, gross-square-prefix-seam-tail,
                            prefix+seam-early-late))
    return anchor, costs, corrections, receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('witness', type=Path)
    parser.add_argument('masses', type=Path)
    parser.add_argument('budgets', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    rows = load_heads(args.witness/'compressed-fees.bin')
    words = args.masses.read_bytes()
    if len(words) != (MIDDLE-LOW+96)*16:
        raise ValueError("reciprocal mass tape has the wrong length")
    masses = [int.from_bytes(words[j:j+16], 'little') for j in range(0, len(words), 16)]
    budgets = [tuple(map(int, line.split())) for line in args.budgets.read_text().splitlines()]
    if len(budgets) != len(rows):
        raise ValueError("row budget has the wrong length")
    for row, budget in zip(rows, budgets, strict=True):
        if prefix_cost(row, masses) + centered_term(SEAM, row[SIZE-1], row[SIZE]) != budget[4]+budget[5]:
            raise ValueError(f"baseline head budget does not match at {budget[0]}")
    knots = (0, 256, 415)
    anchors, costs, corrections, receipt = replay(rows, masses, budgets, knots)
    _, _, _, unsplit = replay(rows, masses, budgets, (0, 415))
    output = args.output
    output.mkdir(parents=True, exist_ok=True)
    tapes = array('q', (x for i in knots for x in rows[i][:SIZE]))
    for correction in corrections:
        tapes.extend(correction)
    if byteorder != 'little':
        tapes.byteswap()
    (output/'head-chords.bin').write_bytes(tapes.tobytes())
    (output/'row-head-chords.tsv').write_text(''.join('\t'.join(map(str, row))+'\n' for row in receipt))
    print(json.dumps(dict(knots=knots, words=len(tapes), baseline_words=len(rows)*SIZE,
                         anchor_costs=anchors, correction_costs=costs, allowance=ALLOWANCE,
                         smallest_margin=min(receipt,key=lambda row: row[5]),
                         largest_added_cost=max(row[6] for row in receipt),
                         unsplit_minimum=min(unsplit,key=lambda row: row[5])), indent=2))


if __name__ == '__main__':
    main()
