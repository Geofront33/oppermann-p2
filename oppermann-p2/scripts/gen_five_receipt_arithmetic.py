#!/usr/bin/env python3
"""Prepare fee blocks and centered sums for five-column Lean receipts."""

import argparse
from pathlib import Path
from struct import iter_unpack

from check_joint_implicit_band import rounded_up
from gen_joint_implicit_centered import centered_chunks


FIRST_SCORE = 1664
FIVE = Path("data/handoff-2026-12-03/five")


def band(row):
    if row < 146:
        start = 25984 + 16 * row
        return start, start + 16
    start = 28320 + 4 * (row - 146)
    return start, start + 4


def read_bank(name):
    return [int(value) for value in (FIVE / f"oppermann-five-mass-{name}.txt").read_text().split()]


def prepare(output, rows):
    charges = {int(line.split()[0]): tuple(map(int, line.split()[3:]))
               for line in (FIVE / "four-layout-charges.tsv").read_text().splitlines()}
    low_mass = read_bank("low")
    middle_mass = read_bank("medium")
    offsets = [0]
    for i in range(442):
        offsets.append(offsets[-1] + band(i)[1] - 416 - FIRST_SCORE)

    with (FIVE / "candidate-packed-fees.bin").open("rb") as tape:
        for i in rows:
            lo, hi = band(i)
            count = offsets[i+1] - offsets[i]
            tape.seek(8 * offsets[i])
            raw = tape.read(8 * count)
            if len(raw) != 8 * count:
                raise ValueError(f"short fee tape at row {i}")
            fees = [fee for (fee,) in iter_unpack("<Q", raw)]
            low = sum(rounded_up(fee*mass, 2**70) for fee, mass in zip(fees, low_mass))
            middle = sum(rounded_up(max(fees[k:k+4])*mass, 2**70)
                         for k, mass in zip(range(1152, 1536, 4), middle_mass))
            chunks = centered_chunks(fees, FIRST_SCORE)
            centered, square, margin = charges[lo]
            if low + middle + sum(chunks) != centered:
                raise ValueError(f"centered debit disagrees with archived row {i}")
            (output / f"row{i}-fees.bin").write_bytes(raw)
            (output / f"row{i}-chunks.txt").write_text("".join(f"{part}\n" for part in chunks))
            print(i, lo, hi, count, low, middle, sum(chunks), centered, square, margin)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("rows", type=int, nargs="+")
    args = parser.parse_args()
    if any(not 0 <= i < 442 for i in args.rows):
        parser.error("row indices must lie in [0, 442)")
    args.output.mkdir(parents=True, exist_ok=True)
    prepare(args.output, args.rows)


if __name__ == "__main__":
    main()
