#!/usr/bin/env python3
"""Propose reference rows for the existing refined joint-sieve quote tables."""

import argparse
from dataclasses import dataclass
from pathlib import Path
import re

from generate_joint_refined_family import aggregate


ROOT = Path(__file__).resolve().parents[1]
FIRST_QUOTE = 2048
ALL_STAGES_AVAILABLE = 6656
DONORS_PER_ROW = 8
EARLY_FEE_FILES = {
    13128: "joint-second-refined-fees.bin",
    13256: "joint-13256-refined-fees.bin",
    13384: "joint-13384-refined-fees.bin",
    13512: "joint-13512-refined-fees.bin",
}
ROW_SPEC = re.compile(
    r"^private theorem row(\d+)[^\n]*\n"
    r"    \(row : InFiniteScore \1 (\d+) n\) : HoldsAt n :=\n"
    r"  RefinedFamily\.holdsAt_of_prices_of_errors .*?\(roughWord:=(\d+)\)",
    re.MULTILINE | re.DOTALL,
)


@dataclass(frozen=True)
class Row:
    low: int
    high: int
    base: int
    fees: tuple[int, ...]

    @property
    def height(self):
        return self.high - 336

    @property
    def width(self):
        return self.high - self.low


@dataclass(frozen=True)
class Transfer:
    first_score: int
    entries: int
    margin: int


def load_rows():
    specs = []
    for source in (ROOT / "OppermannP2").glob("HalfJointRefinedErrorsThrough*.lean"):
        specs.extend(tuple(map(int, row)) for row in ROW_SPEC.findall(source.read_text()))
    specs.sort()
    if not specs or any(before[1] != after[0] for before, after in zip(specs, specs[1:])):
        raise ValueError("expected one contiguous family of refined rows")
    rows = {}
    for low, high, base in specs:
        name = EARLY_FEE_FILES.get(low, f"joint-refined-{low}-fees.bin")
        raw = (ROOT / "data" / name).read_bytes()
        if len(raw) != 5 * (high - 336 - FIRST_QUOTE):
            raise ValueError(f"wrong number of fees in {name}")
        fees = tuple(int.from_bytes(raw[i:i + 5], "little") for i in range(0, len(raw), 5))
        rows[low] = Row(low, high, base, fees)
    return rows


def positive_transfers(rows):
    transfers = {}
    for row in rows.values():
        possible = (donor for donor in rows.values() if donor.low != row.low and donor.width >= row.width)
        nearest = sorted(possible, key=lambda donor: (donor.width - row.width, abs(donor.low - row.low)))
        candidates = {}
        for donor in nearest[:DONORS_PER_ROW]:
            shift = row.low - donor.low
            front = max(ALL_STAGES_AVAILABLE - FIRST_QUOTE, shift)
            donor_fees = donor.fees[front - shift:len(row.fees) - shift]
            if len(donor_fees) != len(row.fees) - front:
                raise ValueError(f"incomplete donor tail for {row.low} from {donor.low}")
            fees = row.fees[:front] + tuple(
                (fee * donor.height + row.height - 1) // row.height for fee in donor_fees
            )
            margin = aggregate(fees, row.low, row.high, row.base)[-1]
            if margin > 0:
                candidates[donor.low] = Transfer(FIRST_QUOTE + front, len(donor_fees), margin)
        if candidates:
            transfers[row.low] = candidates
    return transfers


def select_reference_rows(rows, transfers):
    references = set(rows) - set(transfers)
    uncovered = {low for low, choices in transfers.items() if choices.keys().isdisjoint(references)}
    while uncovered:
        def added_reuse(low):
            saved = sum(transfers[k][low].entries for k in uncovered if low in transfers[k])
            # An already covered row would give up its reused tail if selected.
            if low in transfers and low not in uncovered:
                saved -= rows[low].height - ALL_STAGES_AVAILABLE
            return saved, -low

        reference = max(rows.keys() - references, key=added_reuse)
        references.add(reference)
        uncovered = {low for low in uncovered if low != reference and reference not in transfers[low]}
    assignments = {}
    for low, choices in transfers.items():
        if low not in references:
            assignments[low] = max(
                ((donor, choice) for donor, choice in choices.items() if donor in references),
                key=lambda item: (item[1].entries, item[1].margin),
            )
    return references, assignments


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan", type=Path, help="save the proposed reference assignments as TSV")
    args = parser.parse_args()
    rows = load_rows()
    transfers = positive_transfers(rows)
    references, assignments = select_reference_rows(rows, transfers)
    total = sum(item.entries for _, item in assignments.values())
    print(f"{len(transfers)} of {len(rows)} rows admit a positive transfer.")
    print(f"{len(references)} reference rows support {len(assignments)} receiving rows.")
    print(f"Reused quotes: {total}; four-score representatives: {total // 4}.")
    print(f"Smallest receiving-row margin: {min(item.margin for _, item in assignments.values())}.")
    if args.plan:
        with args.plan.open("w") as out:
            print("row\treference\tfirst_score\treused_quotes\tmargin", file=out)
            for low, (donor, item) in sorted(assignments.items()):
                print(low, donor, item.first_score, item.entries, item.margin, sep="\t", file=out)


if __name__ == "__main__":
    main()
