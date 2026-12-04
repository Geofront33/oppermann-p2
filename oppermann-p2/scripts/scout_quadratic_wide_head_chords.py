#!/usr/bin/env python3
"""Test chord joins across the shared fee panels of the current wide head tape."""

from bisect import bisect_right
from struct import iter_unpack, unpack_from

from gen_quadratic_rebate800_wide_head import (
    ARCHIVE, FIRST_SCORE, HEAD_HEADER, STOP_SCORE, TOP, columns,
)


def above_chord(upper, scaled, start, stop):
    last = stop - 1
    y0, y1 = upper[start], upper[last]
    z0, z1 = scaled[start], scaled[last]
    return all(
        (y1 - y0) * scaled[i] >= (y1 - upper[i]) * z0 + (upper[i] - y0) * z1
        for i in range(start + 1, last)
    )


def validate_quote(score, points, lower, upper, scaled, start, stop, index):
    address, hard, marked = points[index]
    intercept = marked + (address - 33137 - score) * hard
    if not 33537 - lower[start] + score <= address <= TOP:
        raise ValueError(f"physical endpoint outside the range at score {score}, row {start}")
    for i in (start, stop - 1):
        if intercept + upper[i] * hard > scaled[i]:
            raise ValueError(f"failed chord endpoint at score {score}, row {i}")


def main():
    intervals = [
        tuple(map(int, line.split()[:2]))
        for line in (ARCHIVE / "wide-row-checkpoint128-margins.tsv").read_text().splitlines()
    ]
    lower = [lo for lo, _ in intervals]
    upper = [hi - 400 for _, hi in intervals]
    prices = ARCHIVE / "wide-checkpoint128"
    stops = list(map(int, (prices / "panel-stops.tsv").read_text().splitlines()))
    panels = [bisect_right(stops, i) for i in range(len(intervals))]
    fees = [fee for (fee,) in iter_unpack("<Q", (prices / "head-tapes.bin").read_bytes())]
    scores = STOP_SCORE - FIRST_SCORE
    if len(fees) != len(stops) * scores or stops[-1] != len(intervals):
        raise ValueError("unexpected shared head tape dimensions")
    runs = (prices / "head-runs.bin").read_bytes()
    cursor = 0
    original_count = joined_count = 0
    for score, points in columns((ARCHIVE / "affine-head-bands.bin").read_bytes()):
        count, = unpack_from("<H", runs, cursor)
        cursor += 2
        scaled = [
            y * fees[panel * scores + score - FIRST_SCORE]
            for y, panel in zip(upper, panels)
        ]
        joined = []
        start = 0
        for _ in range(count):
            stop, index = HEAD_HEADER.unpack_from(runs, cursor)
            cursor += HEAD_HEADER.size
            if not start < stop <= len(intervals):
                raise ValueError(f"invalid run at score {score}")
            if joined and index == joined[-1][2] and above_chord(upper, scaled, joined[-1][0], stop):
                joined[-1] = joined[-1][0], stop, index
            else:
                joined.append((start, stop, index))
            start = stop
        if start != len(intervals):
            raise ValueError(f"incomplete coverage at score {score}")
        for start, stop, index in joined:
            validate_quote(score, points, lower, upper, scaled, start, stop, index)
        original_count += count
        joined_count += len(joined)
    if cursor != len(runs):
        raise ValueError("unread run data after the last head score")
    print(f"{original_count:,} original endpoint runs")
    print(f"{joined_count:,} chord-joined endpoint runs")
    print(f"{original_count - joined_count:,} joins at fixed fees")


if __name__ == "__main__":
    main()
