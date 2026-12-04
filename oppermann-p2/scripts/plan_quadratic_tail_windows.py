#!/usr/bin/env python3
"""Group the actual common quadratic tail by stage, span and nearby lanes."""

import argparse
from collections import defaultdict
from pathlib import Path
from struct import iter_unpack


PROJECT = Path(__file__).resolve().parent.parent
RECORDS = 19_800
SUFFIX_LANES = 10_389


def windows(quotes: list[tuple[int, int, int]], gap: int):
    current = []
    for quote in quotes:
        if current and quote[0] > current[-1][0] + gap + 1:
            yield current
            current = []
        current.append(quote)
    if current:
        yield current


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gap", type=int, default=3, help="maximum unused lanes to merge across")
    parser.add_argument("--out", type=Path, help="write stage, span, first lane and indexed caps as TSV")
    args = parser.parse_args()
    if args.gap < 0:
        parser.error("--gap must be nonnegative")

    stage_path = PROJECT / "data/handoff-2026-12-03/quadratic/common-tail-stages.bin"
    raw_path = PROJECT / "data/terminal-packed-gap-shared-tail.bin"
    stages = list(iter_unpack("<H", stage_path.read_bytes()))
    raw_quotes = list(iter_unpack("<Q", raw_path.read_bytes()))
    if len(stages) != RECORDS or len(raw_quotes) != RECORDS:
        raise ValueError("incomplete common tail")

    grouped = defaultdict(list)
    for j, ((stage,), (raw,)) in enumerate(zip(stages, raw_quotes, strict=True)):
        address = 13_269 + j
        parity = address % 2
        lane = (address + parity) // 2 - 6_635
        if not 0 <= lane < SUFFIX_LANES:
            raise ValueError(f"invalid suffix lane at quote {j}")
        grouped[stage, 4 + parity].append((lane, j, raw))

    result = []
    used_lanes = 0
    for (stage, span), quotes in sorted(grouped.items()):
        for window in windows(quotes, args.gap):
            first = window[0][0]
            count = window[-1][0] - first + 1
            used_lanes += count
            caps = ",".join(f"{lane-first}:{j}:{raw}" for lane, j, raw in window)
            result.append(f"{stage}\t{span}\t{first}\t{count}\t{caps}")
    if args.out:
        header = "stage\tspan\tfirst_lane\tlane_count\toffset:quote_index:cap\n"
        args.out.write_text(header + "\n".join(result) + "\n", encoding="utf-8")
    print(f"{RECORDS:,} records, {len(grouped):,} stage/span pairs, {len(result):,} windows")
    print(f"{used_lanes:,} comparison lanes, out of {len(grouped)*SUFFIX_LANES:,} full-suffix lanes")


if __name__ == "__main__":
    main()
