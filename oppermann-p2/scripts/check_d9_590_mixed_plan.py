#!/usr/bin/env python3
"""Recheck the proposed H590 analytic-and-physical refund chain."""

import argparse
from collections import defaultdict
from fractions import Fraction
import gzip
import json
from math import floor
import mmap
from pathlib import Path
from struct import iter_unpack, unpack_from

from check_d9_weighted_opening import Q, WIDTH, ceil, cofactor_words, marked_words, prime_mass_prefix


CUTOFF = 256
FIRST_PHYSICAL_BIT = 70
OLD_SCORE = 2361
OLD_TRIM = 1153
OLD_QUOTE = 77062170577
MAX_OLD_WEIGHT = 696


def physical_rows(lanes, physical_score, a, trim, include_diagonal):
    offset = 4 * ceil(2 * (14432 - physical_score) + 16, 4)
    cap = min((WIDTH - 1 - offset) // 4, a - trim)
    prefix = prime_mass_prefix(212)
    ratio = 27**4
    first = CUTOFF + 1 if include_diagonal else 4 * FIRST_PHYSICAL_BIT + 1
    rows = [(0, 0)] * (first - CUTOFF - 1)
    for left in range(first, 385):
        left_mass = prefix[left] - prefix[left - 1]
        address = offset + (2 * (left - 212) + 1) * WIDTH
        denominator = Q**2 * left * (ratio + 11) * trim
        last = cap - left
        if left <= 4 * FIRST_PHYSICAL_BIT:
            last = min(last, 4 * ((left - 1) // 4 + 1))
        count = total = 0
        for right in range(left, last + 1):
            error = lanes[address + 4 * (left + right)]
            if error >= Q:
                continue
            right_mass = prefix[right] - prefix[right - 1]
            divisor = denominator
            if left == right:
                right_mass = max(0, left_mass - 1)
                divisor *= 2
            quote = (left_mass * right_mass * (Q - error) * CUTOFF * ratio * (a + 1 - trim - left - right)
                     // divisor)
            if quote:
                count = right - left + 1
                total += quote
        rows.append((count, total))
    while rows and rows[-1] == (0, 0):
        rows.pop()
    return rows


def check_band(directory, band, lanes, profiles, a8):
    a, trim = band["a"], band["y"]
    opening = json.loads((directory / "opening.json").read_text())
    if (a, CUTOFF, trim) != (opening["score"], opening["Z"], opening["Y"]):
        raise ValueError(f"Different stored marking parameters at score {a}")
    levels = dict(enumerate((j for j, in iter_unpack("<H", (directory / "levels.bin").read_bytes())), CUTOFF // 4))
    methods = defaultdict(list)
    with gzip.open(directory / "methods.tsv.gz", "rt") as stream:
        for line in stream:
            i, j, r, mode, shift, *_ = map(int, line.split())
            methods[i].append((j, r, mode, shift))
    charges = marked_words(CUTOFF, trim, opening["height"], a, levels, methods, profiles, a8, "both", True)
    harmonic = sum(h for _, h, _ in charges)
    spatial = sum(s for _, _, s in charges)
    growth = a + 1 - trim - (OLD_SCORE - OLD_TRIM)
    if growth < 0 or band["right_anchor"] > a:
        raise ValueError(f"Unavailable earlier refund data at score {a}")
    analytic = OLD_QUOTE * OLD_TRIM * (MAX_OLD_WEIGHT + growth) // (trim * MAX_OLD_WEIGHT)
    rows = physical_rows(lanes, band["right_anchor"], a, trim, band["with_diag"])
    physical = sum(credit for _, credit in rows)
    if analytic != band["F_low"] or physical != band["F_physical"] or spatial != band["spatial"]:
        raise ValueError(f"Different directed budget at score {a}")
    margins = []
    for panel in band["panels"]:
        first, past = panel["score"], panel["past"]
        rough, late, _ = cofactor_words(lanes, CUTOFF, trim, first, max(levels) + 1)
        if (rough, late, analytic + physical) != (panel["rough"], panel["late"], panel["refund"]):
            raise ValueError(f"Different physical panel at score {first}")
        left, right = (Fraction(rough * (3 * trim - score - 1), trim) - harmonic - late
                       + analytic + physical - band["rounding"] - 3
                       - spatial * Fraction(9371, 10000)**(score - a) for score in (first, past - 1))
        margin = floor(min(left, right))
        if margin != panel["min_margin"] or margin <= 0:
            raise ValueError(f"Different or nonpositive panel margin at score {first}")
        margins.append(margin)
    return min(margins)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("plan", type=Path)
    parser.add_argument("--profiles", type=Path, required=True)
    parser.add_argument("--a8", type=Path, required=True)
    parser.add_argument("--lanes", type=Path, required=True)
    args = parser.parse_args()
    plan = json.loads(args.plan.read_text())["right_or_diagonal"]
    profiles = {s + 2: [int(word) for word in (args.profiles / f"Width1932Cutoff256Channel{s}.txt").read_text().splitlines()]
                for s in range(1, 14)}
    a8 = unpack_from("<28252Q", args.a8.read_bytes(), 28252 * 8)
    past = 2371
    with args.lanes.open("rb") as stream, mmap.mmap(stream.fileno(), 0, access=mmap.ACCESS_READ) as mapped:
        with memoryview(mapped).cast("Q") as lanes:
            for band in plan["chain"]:
                if not band["a"] <= past < band["stop"]:
                    raise ValueError(f"Gap in the mixed refund plan at score {past}")
                directory = args.plan.parent / band["receipt"]
                margin = check_band(directory, band, lanes, profiles, a8)
                if margin != band["reserve"]:
                    raise ValueError(f"Different band margin at score {band['a']}")
                print(band["a"], band["stop"], band["right_anchor"], margin)
                past = band["stop"]
    if past != 2418:
        raise ValueError("The mixed refund plan must finish at score 2418")


if __name__ == "__main__":
    main()
