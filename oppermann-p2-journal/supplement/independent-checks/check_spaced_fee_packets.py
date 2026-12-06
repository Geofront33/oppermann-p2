#!/usr/bin/env python3
"""Recompute literal SpacedSix fee packets from the released fee words.

Usage: python3 check_spaced_fee_packets.py PATH_TO_OPPERMANN_P2 [--row L ...]
The centered prime estimates are inputs. No Lean development or executable
is used. Add --head-mass-directory to recompute the separate head word.
"""

import argparse
from bisect import bisect_right
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
import re
import sys


SCALE = 10**12
MASS_SCALE = 2**70
FIRST = 1792
MIDDLE = 2816
TAIL = 3200
WIDTH = 128
LAST = 30896
HEX = re.compile(r"0x[0-9a-fA-F]+")
PACKED_BYTES = 20


def require(condition, message):
    if not condition:
        raise ValueError(message)


def ceildiv(a, b):
    return (a + b - 1) // b


def word_lanes(word, count):
    raw = int(word, 16).to_bytes(PACKED_BYTES * count, "little")
    return tuple(int.from_bytes(raw[i:i + PACKED_BYTES], "little")
                 for i in range(0, len(raw), PACKED_BYTES))


def principal(score):
    return ceildiv(SCALE * (6 * score**2 - 3 * score + 2), 6 * score**3)


def upper_error(score):
    if score < 3584:
        return 50000000
    endpoint = ceildiv(4 * 69315 * score * SCALE, 1280000000 * 2**(score // 256))
    return min(66000000, endpoint)


def lower_magnitude(score):
    return ceildiv(SCALE, 12001 if score < 5120 else 44000)


@dataclass(frozen=True)
class Budget:
    lo: int
    hi: int
    debit: int

    @property
    def height(self):
        return self.hi - 400

    def __str__(self):
        return f"[{self.lo},{self.hi}]"


class FeeFiles:
    def __init__(self, directory):
        self.directory = directory
        self.bundle_starts = sorted(
            int(path.name.removeprefix("PackedSharpFeeBundle").removesuffix("Data.lean"))
            for path in directory.glob("PackedSharpFeeBundle*Data.lean")
        )

    @lru_cache(maxsize=2)
    def read(self, name):
        return (self.directory / name).read_text(encoding="utf-8")

    def row(self, budget, data):
        suffix = "Data.lean" if data else ".lean"
        name = f"PackedSharpFee{budget.lo}{suffix}"
        if not (self.directory / name).is_file():
            index = bisect_right(self.bundle_starts, budget.lo) - 1
            require(index >= 0, f"No fee file for {budget}")
            name = f"PackedSharpFeeBundle{self.bundle_starts[index]}{suffix}"
        text = self.read(name)
        namespace = f"PromotedCutoff.EvenFee{budget.lo}"
        _, found, tail = text.partition(f"namespace {namespace}\n")
        require(found, f"Fee namespace absent for {budget} in {name}")
        return tail.split(f"end {namespace}", 1)[0]


def read_budgets(directory):
    text = (directory / "SpacedSixBudgets.lean").read_text(encoding="utf-8")
    budgets = {}
    end = 4992
    for lo, hi, base, debit in re.findall(r"⟨(\d+),(\d+),(\d+),(\d+)⟩", text):
        lo, hi, debit = int(lo), int(hi), int(debit)
        require(lo == end < hi <= lo + 128, f"Bad score cover at [{lo},{hi}]")
        budgets[lo] = Budget(lo, hi, debit)
        end = hi
    require(len(budgets) == 632 and end == 31296, "Expected the 632 released budgets")
    return budgets


def read_rates(directory, max_height):
    useful = (max_height - TAIL + WIDTH - 1) // WIDTH
    definitions = (
        ("CommonScaleRateBank.lean", "principalWords", principal),
        ("SharpCenteredRateBank.lean", "fallWords", lambda k: upper_error(k + 1)),
    )
    for name, label, formula in definitions:
        text = (directory / name).read_text(encoding="utf-8")
        match = re.search(rf"def {label} : Array ℕ := #\[(.*?)\]", text, re.S)
        require(match is not None, f"Missing {label} in {name}")
        words = HEX.findall(match[1])
        require(len(words) >= useful, f"Short reciprocal-rate bank in {name}")
        for packet in range(useful):
            start = TAIL + WIDTH * packet
            lanes = word_lanes(words[packet], WIDTH)
            for index, actual in enumerate(reversed(lanes)):
                score = start + index
                expected = formula(score)
                if label == "fallWords":
                    expected += lower_magnitude(start)
                require(actual == expected, f"{label}, score {score}: {actual} != {expected}")


def read_fees(files, budget):
    data = files.row(budget, data=True)
    words = re.search(r"def prices : Prices := ⟨#\[(.*?)\], #\[(.*?)\]⟩", data, re.S)
    require(words is not None, f"Missing packed prices for {budget}")
    require(re.search(rf"def fee := prices\.fee {budget.height}\b", data),
            f"Fee cutoff does not match {budget}")
    head, tail = [HEX.findall(array) for array in words.groups()]
    require(len(head) == (TAIL - FIRST) // WIDTH, f"Bad head page count at {budget}")
    require(len(tail) == (budget.height - TAIL + WIDTH - 1) // WIDTH,
            f"Bad tail page count at {budget}")
    fees = [0] * FIRST
    for word in head:
        fees.extend(word_lanes(word, WIDTH))
    previous_successor = None
    for i, word in enumerate(tail):
        start = TAIL + WIDTH * i
        length = min(WIDTH, budget.height - start)
        lanes = word_lanes(word, length + 1)
        if previous_successor is not None:
            require(lanes[0] == previous_successor,
                    f"Packet successor fee does not match the next word, score {start} at {budget}")
        previous_successor = lanes[-1]
        fees.extend(lanes[:-1])
    require(previous_successor == 0 and len(fees) == budget.height,
            f"Final successor fee must vanish at {budget}")
    return fees + [0]


def three_terms(fees, start, stop):
    main, fall, rise = 0, 0, 0
    for score in range(start, stop):
        price, successor = fees[score:score + 2]
        main += price * principal(score)
        if price >= successor:
            fall += (price - successor) * upper_error(score + 1)
        else:
            rise += (successor - price) * lower_magnitude(score + 1)
    return main, fall, rise


def read_head_masses(directory):
    low, middle = (tuple(map(int, (directory / f"oppermann-five-mass-{section}.txt").read_text().split()))
                   for section in ("low", "medium"))
    require(len(low) == MIDDLE - 1664 and len(middle) == (TAIL - MIDDLE) // 4,
            "Wrong dimensions in the head mass bank")
    require(min(low) >= 0 and min(middle) >= 0, "Negative head mass")
    return low, middle


def verify(files, budget, masses, verbose):
    fees = read_fees(files, budget)
    proof = files.row(budget, data=False)
    match = re.search(r"private def amounts : Array ℕ := #\[(.*?)\]", proof, re.S)
    require(match is not None, f"Missing packet amounts for {budget}")
    stored = [int(value) for value in match[1].split(",") if value.strip()]
    expected = []
    for packet, start in enumerate(range(TAIL, budget.height, WIDTH)):
        stop = min(start + WIDTH, budget.height)
        main, fall, rise = three_terms(fees, start, stop)
        value = main + fall + rise
        require(packet < len(stored) and stored[packet] == value,
                f"{budget}, packet {packet}, scores [{start},{stop}): expected {value}, "
                f"got {stored[packet] if packet < len(stored) else 'no amount'}")
        expected.append(value)
        if verbose:
            print(f"{budget}\t{packet}\t{start}\t{stop}\t{main}\t{fall}\t{rise}\t{value}")
    require(len(expected) == len(stored), f"Unexpected extra packet totals for {budget}")
    summed = re.search(r"private theorem summed : .*?range (\d+),amount i\)=(\d+)", proof)
    require(summed is not None and (int(summed[1]), int(summed[2])) == (len(expected), sum(expected)),
            f"Wrong packet total for {budget}")
    tail = re.search(r"theorem tailBound : .*?bucket 3200 (\d+).*?≤ \((\d+):ℝ\)", proof)
    tail_word = ceildiv(sum(expected), SCALE)
    require(tail is not None and (int(tail[1]), int(tail[2])) == (budget.height, tail_word),
            f"Wrong final tail rounding at {budget}")
    head = re.search(r"theorem head_eq : .*?\+middleWord fee=(\d+)", proof)
    require(head is not None, f"Missing declared head cost at {budget}")
    head_word = int(head[1])
    if masses is not None:
        low, middle = masses
        low_word = sum(ceildiv(fees[k] * mass, MASS_SCALE)
                       for k, mass in enumerate(low, 1664))
        middle_word = sum(ceildiv(max(fees[k:k + 4]) * mass, MASS_SCALE)
                          for k, mass in zip(range(MIDDLE, TAIL, 4), middle))
        require(low_word + middle_word == head_word, f"Wrong head-word readout at {budget}")
    paid = re.search(r"theorem paidMass : .*?bucket 1792 (\d+).*?≤ \((\d+):ℝ\)", proof)
    require(paid is not None and (int(paid[1]), int(paid[2])) == (budget.height, budget.debit),
            f"Paid word differs from budget for {budget}")
    slack = budget.debit - head_word - tail_word
    require(slack >= 0, f"Unfunded marked word for {budget}")
    return len(expected), head_word, tail_word, slack


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="release package's oppermann-p2 directory")
    parser.add_argument("--row", type=int, action="append", help="check this lower score, repeatable")
    parser.add_argument("--head-mass-directory", type=Path,
                        help="optional directory with oppermann-five-mass-{low,medium}.txt")
    parser.add_argument("--packet-terms", action="store_true",
                        help="print one tab-separated line per packet with its three subtotals")
    args = parser.parse_args()
    directory = args.project / "generated/spaced"
    if not directory.is_dir():
        directory = args.project / "oppermann-p2/generated/spaced"
    budgets = read_budgets(directory)
    chosen = sorted(set(args.row or budgets))
    unknown = set(chosen) - budgets.keys()
    if unknown:
        parser.error(f"unknown row lower scores: {sorted(unknown)}")
    max_height = max(budgets[lo].height for lo in chosen)
    read_rates(directory, max_height)
    masses = read_head_masses(args.head_mass_directory) if args.head_mass_directory else None
    files = FeeFiles(directory)
    packets = 0
    min_slack = None
    if args.packet_terms:
        print("row\tpacket\tfirst\tstop\tprincipal\tdecreases\tincreases\ttotal")
    for lo in chosen:
        budget = budgets[lo]
        count, head, tail, slack = verify(files, budget, masses, args.packet_terms)
        packets += count
        min_slack = (slack, lo) if min_slack is None else min(min_slack, (slack, lo))
        if args.row:
            print(f"{budget} PASS {count} exact packets, head={head}, tail={tail}, slack={slack}")
    if not args.row:
        require(packets == 110066, f"Unexpected aggregate packet count: {packets}")
    status = "recomputed" if masses is not None else "declared head costs used"
    print(f"PASS {packets:,} exact packets across {len(chosen)} rows ({status}); "
          f"smallest slack {min_slack[0]:,} at {budgets[min_slack[1]]}")


if __name__ == "__main__":
    try:
        main()
    except (IndexError, KeyError, OSError, ValueError) as error:
        sys.exit(f"FAIL: {error}")
