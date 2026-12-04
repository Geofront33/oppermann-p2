#!/usr/bin/env python3
"""Extract the common five-column ceilings and their integer moment receipts."""

import argparse
from fractions import Fraction
from pathlib import Path
from struct import iter_unpack, pack

from gen_five_receipt_arithmetic import FIVE, band
from check_joint_implicit_band import rounded_up
from gen_joint_implicit_centered import centered_term


SCALE = 10**40
BOUNDS = {4: (13138, 33124, 28320), 16: (15474, 33136, 25984)}
CHUNK = 256


def load_best():
    best = {span: {} for span in BOUNDS}
    for stage in range(2429):
        data = (FIVE / "limits" / f"{stage}.bin").read_bytes()
        for span, address, value in iter_unpack("<BHQ", data):
            first, last, _ = BOUNDS[span]
            table = best[span]
            if first <= address <= last and (address not in table or value < table[address][0]):
                table[address] = (value, stage)
    return best


def verify_fees(best):
    checked = 0
    with (FIVE / "candidate-packed-fees.bin").open("rb") as tape:
        for row in range(442):
            lo, hi = band(row)
            height = hi - 416
            count = height - 1664
            fees = [fee for (fee,) in iter_unpack("<Q", tape.read(8 * count))]
            for address, (ceiling, _) in best[hi-lo].items():
                k = address - (33536-lo) - 1
                if rounded_up(ceiling, height) != fees[k-1664]:
                    raise ValueError(f"row {row} differs from the common ceiling at score {k}")
                checked += 1
    print(f"Matched {checked} archived fees")


def export(output, best):
    receipts = {}
    for span, (first, last, start) in BOUNDS.items():
        table = best[span]
        entries = [table[a] for a in range(first, last+1)]
        prices = [value for value, _ in entries]
        next_price = prices[1:] + [0]
        (output / f"span{span}-ceilings.bin").write_bytes(b"".join(pack("<Q", value) for value in prices))
        (output / f"span{span}-stages.bin").write_bytes(b"".join(pack("<H", stage) for _, stage in entries))
        baseline = 33536-start+1
        columns = []
        for j in range(9):
            reciprocals = ((ceiling*SCALE, (a-baseline)**(j+1))
                           for a, ceiling in zip(range(first, last+1), prices))
            if j % 2 == 0:
                columns.append([rounded_up(n, d) for n, d in reciprocals])
            else:
                columns.append([n//d for n, d in reciprocals])
        columns.append([max(0, a-b) for a, b in zip(prices, next_price)])
        columns.append([max(0, b-a) for a, b in zip(prices, next_price)])
        totals = [sum(col) for col in columns]
        receipts[span] = totals
        (output / f"span{span}-totals.txt").write_text("".join(f"{value}\n" for value in totals))
        parts = [[sum(col[j:j+CHUNK]) for j in range(0, len(col), CHUNK)] for col in columns]
        (output / f"span{span}-chunks.txt").write_text("".join(
            " ".join(map(str, column)) + "\n" for column in parts))
        print(span, len(prices), max(stage for _, stage in entries), *totals)
    return receipts


def verify_margins(totals):
    archived = {int(words[0]): int(words[-1])
                for line in (FIVE / "four-layout-charges.tsv").read_text().splitlines()
                if (words := line.split())}
    results = []
    with (FIVE / "candidate-packed-fees.bin").open("rb") as tape:
        for row in range(442):
            lo, hi = band(row)
            span = hi-lo
            first, last, anchor = BOUNDS[span]
            height = hi-416
            fees = [fee for (fee,) in iter_unpack("<Q", tape.read(8*(height-1664)))] + [0]
            first_score = first-(33536-lo)-1
            exact = sum(centered_term(k, fees[k-1664], fees[k-1663]) for k in range(first_score, height))
            polynomial = sum((anchor-lo)**r * totals[span][r] for r in range(9))
            down, up = totals[span][9:]
            budget = (Fraction(polynomial, SCALE*height) + Fraction(down*21_107_000, height*10**12)
                      + Fraction(up, height*12001) + 6*(last-first+1))
            upper = rounded_up(budget.numerator, budget.denominator)
            extra = upper-exact
            margin = archived[lo]-extra
            if margin <= 0:
                raise ValueError(f"nonpositive shared tail margin at row {row}")
            results.append((margin, row, extra))
    for row in (37, 38):
        print("Seam margin", results[row])
    print("Minimum margin", min(results))
    print("Largest increase", max(result[2] for result in results))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--verify-margins", action="store_true")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    best = load_best()
    verify_fees(best)
    totals = export(args.output, best)
    if args.verify_margins:
        verify_margins(totals)


if __name__ == "__main__":
    main()
