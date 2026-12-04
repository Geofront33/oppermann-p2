#!/usr/bin/env python3
"""Estimate a D9 spatial allowance by grouping equal shapes and densities."""

import argparse
from fractions import Fraction
from itertools import groupby
from math import ceil, isqrt
from pathlib import Path

from gen_d9_coarse_band import rectangle, rectangle_quote
from gen_terminal_1837_spatial import fraction, product
from gen_terminal_bands import Q


RATIO = Fraction(177, 250)


def run_price(base, first, last, mode, shift):
    width = last - first + 1
    price = base * (1 - RATIO**width) / (1 - RATIO)
    if mode != 3:
        return ceil(price)
    # The length ratio in ordinary D7 is largest at the left endpoint.
    two = Fraction(2)
    squared = price**2 * (1 + two**(shift - first)) / (1 + two**(shift - last))
    root = isqrt(squared.numerator // squared.denominator)
    return root + (root**2 < squared)


def right_price(i, anchored, first, last, mode, shift, density):
    base = rectangle(mode, shift, i, last, 4 * anchored, density)[1]
    return run_price(base,first,last,mode,shift)


def grouped_rows(anchor, cutoff, mark, profiles, methods):
    for i, records in groupby(methods,key=lambda row:row[0]):
        if not cutoff//4 <= i < (mark+3)//4-21:
            continue
        rows = list(records)
        level = rows[0][1]
        q = (level+3)//4
        first = min(q-2,max(0,(anchor-1)//2+1-(i+22)))
        if [r for _,actual,r,*_ in rows if actual==level] != list(range(q-2)):
            raise ValueError(f"incomplete marked bit {i}")
        packed = []
        if first:
            packed.append((0,first,5,0,1,first,0,0,0,0,0))
        cells = []
        for _,_,r,mode,shift,*_ in rows[first:]:
            density = fraction(623,1000) if r>=15 else Q
            if q-r<=15:
                density = min(density,profiles[q-r][level])
                zone = r
            else:
                zone = -1 if r>=15 else -2
            cells.append((r,mode,shift if mode in (3,4) else 0,density,zone))
        for (mode,shift,density,_), entries in groupby(cells,key=lambda cell:cell[1:]):
            run = list(entries)
            left,right = run[0][0],run[-1][0]
            _,end_word,roots = rectangle_quote(mode,shift,i,right,4*anchor,density)
            debit = run_price(end_word,left,right,mode,shift)
            packed.append((left,len(run),mode,shift,end_word,debit,*roots))
        yield i, packed


def save_receipts(args, profiles):
    total = records = 0
    norm = fraction(248*args.cutoff,400)
    with args.methods.open() as raw, args.receipts.open("w") as output:
        words = (tuple(map(int,line.split())) for line in raw)
        for i, row in grouped_rows(args.anchor,args.cutoff,args.mark,profiles,words):
            debit = sum(run[5] for run in row)
            weight = fraction(args.mark-max(args.cutoff,4*i),args.mark)
            total += product(weight,product(norm,debit))
            records += len(row)
            for run in row:
                output.write(" ".join(map(str,(i,*run)))+"\n")
    print(f"{args.anchor}: {records} run receipts, proposed spatial total {total}")


def scout(anchor, cutoff, mark, profiles, methods, allowance):
    normalization = fraction(248 * cutoff, 400)
    old = grouped = count = runs = 0
    for i, records in groupby(methods, key=lambda row: row[0]):
        rows = list(records)
        if not cutoff // 4 <= i < (mark + 3) // 4 - 21:
            continue
        level = rows[0][1]
        quarter = (level + 3) // 4
        first = min(quarter - 2, max(0, (anchor - 1) // 2 + 1 - (i + 22)))
        if [r for _, _, r, *_ in rows] != list(range(quarter - 2)):
            raise ValueError(f"incomplete marked bit {i}")
        cells = []
        for _, _, r, mode, shift, *_ in rows[first:]:
            density = fraction(623, 1000) if r >= 15 else Q
            if quarter - r <= 15:
                density = min(density, profiles[quarter - r][level])
            cells.append((r, mode, shift if mode in (3, 4) else 0, density))
        before = after = first * product(normalization, 1)
        count += len(cells)
        for (mode, shift, density), items in groupby(cells, key=lambda cell: cell[1:]):
            run = list(items)
            runs += 1
            before += sum(product(normalization, rectangle(mode, shift, i, r, 4 * anchor, density)[1])
                          for r, _, _, _ in run)
            end_price = right_price(i, anchor, run[0][0], run[-1][0], mode, shift, density)
            after += product(normalization, end_price + allowance * len(run))
        weight = fraction(mark - max(cutoff, 4 * i), mark)
        old += product(weight, before)
        grouped += product(weight, after)
    return count, runs, old, grouped


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anchor", type=int, required=True)
    parser.add_argument("--cutoff", type=int, required=True)
    parser.add_argument("--mark", type=int, required=True)
    parser.add_argument("--width", type=int, default=2304)
    parser.add_argument("--profiles", type=Path, required=True)
    parser.add_argument("--methods", type=Path, required=True)
    parser.add_argument("--allowance", type=int, default=200,
                        help="hypothetical directed allowance per rectangle for the scout")
    parser.add_argument("--receipts", type=Path, help="write directed per-run integer receipts")
    args = parser.parse_args()
    profiles = {
        channel + 2: list(map(int, (args.profiles /
            f"Width{args.width}Cutoff{args.cutoff}Channel{channel}.txt").read_text().splitlines()))
        for channel in range(1, 14)
    }
    if args.receipts:
        save_receipts(args,profiles)
        return
    with args.methods.open() as raw:
        words = (tuple(map(int, line.split())) for line in raw)
        count, runs, old, grouped = scout(args.anchor, args.cutoff, args.mark, profiles, words, args.allowance)
    print(f"{args.anchor}: {count} rectangles, {runs} runs, exact {old}, candidate {grouped}, extra {grouped-old}")


if __name__ == "__main__":
    main()
