#!/usr/bin/env python3
"""Pool the two physical row widths into one absolute-address route."""

import argparse
import gzip
from itertools import groupby
from pathlib import Path
from struct import iter_unpack, pack


ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT/'data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase'
HEAD_SIZE = 6593
ROW_COUNT = 544


def export_head(folder):
    rows = gzip.decompress((folder/'head-routes.bin.gz').read_bytes())
    if len(rows)!=4*ROW_COUNT*HEAD_SIZE or rows!=rows[:4*HEAD_SIZE]*ROW_COUNT:
        raise ValueError('the head route differs across rows')
    head = [route for route, in iter_unpack('<I',rows[:4*HEAD_SIZE])]
    if any(route&1023 for route in head):
        raise ValueError('a nonzero head offset needs to be carried into Lean')
    (folder/'head-levels.bin').write_bytes(b''.join(pack('<H',route>>10) for route in head))
    print(f'{HEAD_SIZE} common head levels')


def read_tail(folder):
    tail = [list(iter_unpack('<QI',(folder/f'tail-{width}.bin').read_bytes())) for width in (1,4)]
    if tuple(map(len,tail)) != (22703,22575):
        raise ValueError('unexpected width-1 or width-4 tail length')
    return tail


def export_tail(folder, original):
    labels = [0,*range(1601,2817),*range(2820,3201,4),*range(3205,6402,4),*range(6409,8194,8)]
    assert len(labels)==2337
    ordinal = {label:j for j,label in enumerate(labels)}
    tail = read_tail(folder)
    starts = [10435,10566]
    raw = {}
    for start,entries in zip(starts,tail,strict=True):
        for s,(_,route) in enumerate(entries,start):
            if s in raw and raw[s]!=route:
                raise ValueError(f'the tail route differs at address {s}')
            raw[s]=route

    runs = []
    end = 0
    for code,entries in groupby((raw[s] for s in range(10435,33141))):
        end += sum(1 for _ in entries)
        runs.append((end,ordinal[code>>10],code&1023))
    (folder/'common-tail-runs.bin').write_bytes(b''.join(pack('<HHH',*run) for run in runs))
    print(f'{end} common tail addresses in {len(runs)} runs')

    if original is not None:
        for width,start,entries,reference in zip((1,4),starts,tail,read_tail(original),strict=True):
            gain,address,route = max(
                (new-old,address,route)
                for address,((new,route),(old,_)) in enumerate(zip(entries,reference,strict=True),start)
            )
            print(f'width {width}: maximum raw increase {gain} at address {address}, '
                  f'level {route>>10}, offset {route&1023}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('folder',type=Path,nargs='?',default=DATA)
    parser.add_argument('--tail-only', action='store_true', help='use only the two physical tail tapes')
    parser.add_argument('--compare-with', type=Path, help='report raw increases over another pair of tail tapes')
    args = parser.parse_args()
    if not args.tail_only:
        export_head(args.folder)
    export_tail(args.folder,args.compare_with)
