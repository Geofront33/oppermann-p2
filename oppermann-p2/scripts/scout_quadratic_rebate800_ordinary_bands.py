#!/usr/bin/env python3
"""Generate shared affine head intervals for the simplified rebate-800 replay."""

import argparse
from bisect import bisect_left
from pathlib import Path
from struct import Struct, iter_unpack, unpack_from

from scout_quadratic_rebate800_endpoints import ARCHIVE, PANELS, MAX_OFFSET, native_frames

GUARD = 25000
FIRST_SCORE, HEAD_SCORES = 1600, 6593
HEADER = Struct('<HH')
BAND = Struct('<HHHqq')
LO = tuple(29504 + 4*r if r < 416 else 31168 + (r-416) for r in range(544))
TRIM = tuple(lo + (4 if r < 416 else 1) - 400 for r, lo in enumerate(LO))


def ranges(words, prices, score):
    for panel, stop in enumerate(PANELS):
        first = PANELS[panel-1] if panel else 0
        price = unpack_from('<Q', prices, 8*(panel*HEAD_SCORES+score-FIRST_SCORE))[0] + GUARD
        while first < stop:
            address = 33537 + score - LO[first]
            hard, mark = words[address]
            slope = price - hard
            base = mark + (address + 400 - 33537 - score)*hard
            if base > TRIM[first]*slope:
                raise ValueError(f'cap fails at score {score}, row {first}, excess {base-TRIM[first]*slope}')
            width_limit = bisect_left(LO, LO[first]+MAX_OFFSET+1, first, stop)
            last = first
            while last+1 < width_limit and (slope >= 0 or base <= TRIM[last+1]*slope):
                last += 1
            yield first, last, address, hard, mark
            first = last+1


def run(source, bank, baseline, output):
    levels = tuple(value for value, in iter_unpack('<H', (baseline/'head-levels.bin').read_bytes()))
    prices = (baseline/'head-envelopes.bin').read_bytes()
    if len(levels) != HEAD_SCORES or len(prices) != 8*HEAD_SCORES*len(PANELS):
        raise ValueError('missing head table rows or scores')
    total_bands, state_points, max_offset, max_column = 0, 0, 0, 0
    earlier = 0
    temporary = output.with_suffix('.tmp')
    with temporary.open('wb') as written:
        for level, words in native_frames(source, bank, baseline, levels, ordinary_two=True):
            points = set()
            while earlier < HEAD_SCORES and levels[earlier] == level:
                score = FIRST_SCORE + earlier
                bands = tuple(ranges(words, prices, score))
                written.write(HEADER.pack(score, len(bands)))
                written.writelines(BAND.pack(*band) for band in bands)
                points.update(band[2] for band in bands)
                max_offset = max(max_offset, *(LO[last]-LO[first] for first, last, *_ in bands))
                max_column = max(max_column, len(bands))
                total_bands += len(bands)
                earlier += 1
            state_points += len(points)
    if earlier != HEAD_SCORES:
        raise ValueError(f'only generated {earlier} head scores')
    temporary.replace(output)
    print(f'{HEAD_SCORES*544:,} requests, {total_bands:,} affine intervals, '
          f'{state_points:,} stage endpoints, maximum offset {max_offset}, '
          f'largest column {max_column}, {output.stat().st_size:,} bytes')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('bank', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--baseline', type=Path, default=ARCHIVE)
    args = parser.parse_args()
    run(args.source.resolve(), args.bank.resolve(), args.baseline.resolve(), args.output.resolve())


if __name__ == '__main__':
    main()
