#!/usr/bin/env python3
"""Turn verified-layout native choices into one shared head schedule and tail runs."""

import argparse
from bisect import bisect_right
from itertools import groupby
import json
from pathlib import Path
from struct import iter_unpack, pack


def load(path, layout):
    return [word for word, in iter_unpack(layout, path.read_bytes())]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('witness', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--uniform-width', type=int, choices=(4,8,16,32))
    parser.add_argument('--score-range', type=int, nargs=3, default=(29504,31168,4),
                        metavar=('FIRST', 'LAST', 'WIDTH'), help='closed score range and its row width')
    parser.add_argument('--allow-offsets', action='store_true',
                        help='allow head offsets 0 and 4 and store each tail run offset')
    args = parser.parse_args()
    first, last, row_width = args.score_range
    if not 29504 <= first < last <= 31552 or row_width not in (1,2,4) or (last-first) % row_width:
        parser.error('use an aligned nonempty range inside [29504, 31552] and row width 1, 2 or 4')
    stages = load(args.witness/'head-stages.bin', '<H')
    head_offsets = load(args.witness/'head-offsets.bin', '<H')
    raw_tail = load(args.witness/'tail-routes.bin', '<I')
    if args.uniform_width is None:
        labels = [0, *range(1601, 2817), *range(2820, 3201, 4),
                  *range(3203, 6402, 2), *range(6405, 8194, 4)]
    else:
        width = args.uniform_width
        labels = [0, *range(1600+width,3201,width), *range(3201+width,8194,width)]
    if (len(stages) != 6593 or len(head_offsets) != ((last-first)//row_width)*len(stages)
            or len(raw_tail) != last-472-8193):
        raise ValueError('unexpected compressed route dimensions')
    predicted = [labels[bisect_right(labels, k)-1] for k in range(1600, 8193)]
    max_tail_offset = 512 if args.allow_offsets else 0
    accepted_head_offsets = {0,4} if args.allow_offsets else {0}
    if stages != predicted or not set(head_offsets) <= accepted_head_offsets:
        raise ValueError('fee route uses a different head stage or an unsupported head offset')
    if any((word & 1023) > max_tail_offset for word in raw_tail):
        raise ValueError('fee route uses an unsupported tail offset')
    ordinal = {label: i for i, label in enumerate(labels)}
    runs, end = [], 0
    for word, group in groupby(raw_tail):
        label = word >> 10
        end += sum(1 for _ in group)
        runs.append((end,ordinal[label],word & 1023) if args.allow_offsets else (end,ordinal[label]))
    args.output.mkdir(parents=True, exist_ok=True)
    layout = '<HHH' if args.allow_offsets else '<HH'
    (args.output/'tail-stage-runs.bin').write_bytes(b''.join(pack(layout, *run) for run in runs))
    print(json.dumps(dict(head_scores=len(stages), head_reads=len(head_offsets),
                         head_offsets=sorted(set(head_offsets)), tail_offsets=sorted({word & 1023 for word in raw_tail}),
                         tail_reads=len(raw_tail), tail_stage_runs=len(runs),
                         distinct_tail_stages=len({word >> 10 for word in raw_tail})), indent=2))


if __name__ == '__main__':
    main()
