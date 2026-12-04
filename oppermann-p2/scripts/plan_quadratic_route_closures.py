#!/usr/bin/env python3
"""Size the actual head and tail address closures for the unit-axis replay."""

import argparse
import json
from pathlib import Path
from struct import iter_unpack

from plan_quadratic_unit_suffix import LAST_STAGE, TAIL_RUNS, TERMINAL_HIGH, head_slot


STOP = TERMINAL_HIGH + 1
UNIVERSE = (1 << STOP) - 1


def interval(first, stop):
    return ((1 << (stop-first)) - 1) << first


def extent(bits):
    return ((bits & -bits).bit_length()-1, bits.bit_length()) if bits else (0, 0)


def read_schedule(path):
    rows = [tuple(map(int,line.split())) for line in path.read_text().splitlines()]
    if [stage for stage, _, _ in rows] != list(range(1,LAST_STAGE+1)):
        raise ValueError('incomplete nominal stage schedule')
    if any(score <= 0 or size < 0 for _, score, size in rows):
        raise ValueError('invalid group parameters')
    return [(0,0,0)] + [row for row in rows if row[2] > 0]


def requests(schedule, tail_runs):
    last = 0
    active = {stage for stage, _, _ in schedule}
    recorded = []
    for stage in range(LAST_STAGE+1):
        if stage in active:
            last = stage
        recorded.append(last)

    head, tail = [{} for _ in range(2)]
    head_pattern = sum(1 << (4*i) for i in range(416))
    for score in range(1600,8193):
        stage = recorded[head_slot(score)]
        head[stage] = head.get(stage,0) | (head_pattern << (2373+score))

    lower = 0
    for upper, slot in iter_unpack('<HH',tail_runs):
        if not lower < upper <= 22503 or slot > LAST_STAGE:
            raise ValueError('invalid tail run')
        stage = recorded[slot]
        tail[stage] = tail.get(stage,0) | interval(10566+lower,10566+upper)
        lower = upper
    if lower != 22503:
        raise ValueError('incomplete tail tape')
    return head,tail


def predecessors(values, score, size):
    if not values:
        return 0
    first, _ = extent(values)
    last = min(max(2,size),(TERMINAL_HIGH-first)//score)
    previous = 0
    for j in range(last+1):
        previous |= values << (j*score)
    return previous & UNIVERSE


def downstream(schedule, reads):
    needed = reads.copy()
    for i in reversed(range(1,len(schedule))):
        _, score, size = schedule[i]
        needed[i-1] |= predecessors(needed[i],score,size)
    return needed


def unpadded_bytes(bits, score):
    return 16*(bits.bit_count() + sum((bits >> (m*score)).bit_count() for m in range(1,5)))


def storage(schedule, needed, reads, stride):
    indices = list(range(0,len(schedule),stride))
    if indices[-1] != len(schedule)-1:
        indices.append(len(schedule)-1)
    suffix, interval_bytes, sparse = 0, 0, 0
    for i in indices:
        bits, score = needed[i], schedule[i][1]
        left, right = extent(bits)
        if bits:
            suffix += unpadded_bytes(interval(left,STOP),score)
            interval_bytes += unpadded_bytes(interval(left,right),score)
        sparse += unpadded_bytes(bits,score)

    independent_bytes = 0
    for first, stop in zip(indices,indices[1:]):
        bits = 0
        for i in reversed(range(first+1,stop+1)):
            _, score, size = schedule[i]
            bits = predecessors(bits | reads[i],score,size)
        independent_bytes += unpadded_bytes(bits | reads[first],schedule[first][1])
    return dict(anchors=len(indices),suffix_bytes=suffix,interval_bytes=interval_bytes,
                sparse_bytes=sparse,independent_anchor_bytes=independent_bytes)


def range_report(schedule, needed, reads, low, high):
    indices = [i for i, (stage,_,_) in enumerate(schedule) if low <= stage <= high]
    bounds = [extent(needed[i]) for i in indices]
    counts = [needed[i].bit_count() for i in indices]
    suffix = sum(STOP-left for left,right in bounds if right)
    envelope = sum(right-left for left,right in bounds)
    return dict(stages=len(indices), direct_addresses=sum(reads[i].bit_count() for i in indices),
                downstream_addresses=sum(counts), interval_addresses=envelope, suffix_addresses=suffix,
                lowest=min(left for left,right in bounds if right), highest=max(right for _,right in bounds)-1,
                min_closure=min(counts),max_closure=max(counts))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('schedule',type=Path,help='TSV printed by export_quadratic_unit_schedule.lean')
    parser.add_argument('--tail-runs',type=Path,default=TAIL_RUNS)
    args = parser.parse_args()
    schedule = read_schedule(args.schedule)
    head,tail = requests(schedule,args.tail_runs.read_bytes())
    reads = [head.get(stage,0) | tail.get(stage,0) for stage,_,_ in schedule]
    needed = downstream(schedule,reads)
    print(json.dumps(dict(
        nominal_transitions=LAST_STAGE, active_transitions=len(schedule)-1,
        head_addresses=sum(bits.bit_count() for bits in head.values()),
        tail_addresses=sum(bits.bit_count() for bits in tail.values()),
        directly_requested_addresses=sum(bits.bit_count() for bits in reads),
        direct_positive_hard_and_mark_bytes=16*sum(bits.bit_count() for bits in reads),
        tiers={f'{low}-{high}':range_report(schedule,needed,reads,low,high)
               for low,high in ((0,1216),(1217,1312),(1313,2912),(2913,3360))},
        endpoint_strides={step:storage(schedule,needed,reads,step) for step in (1,2,4,8,16,32,64)},
        selected={stage:dict(score=score,group_size=size,direct=reads[i].bit_count(),
                             downstream=needed[i].bit_count(),extent=extent(needed[i]))
                  for i,(stage,score,size) in enumerate(schedule)
                  if stage in (0,4,7,1216,1312,1800,2300,2912,3200,3359,3360)},
    ),indent=2))


if __name__ == '__main__':
    main()
