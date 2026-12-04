#!/usr/bin/env python3
"""Replay native chosen marked routes with exact and compact high-channel reads."""

import argparse
from itertools import groupby
from pathlib import Path
from struct import iter_unpack, unpack

from scout_compressed_quadratic_unit_candidate import PHYSICAL_COUNT, Q


def unpack_checkpoint(path):
    def signed(raw):
        return -(raw//2) if raw%2 else raw//2
    return [tuple(map(signed, row)) for row in iter_unpack("<10Q", path.read_bytes())]


def group(directory):
    rows = [tuple(map(int, row.split())) for row in (directory / "group.txt").read_text().splitlines()]
    return *rows[0], rows[1:]


def ceildiv(value, divisor):
    return -((-value)//divisor)


def route_inputs(hard_bank, previous, latest):
    original = unpack(f"<{2*PHYSICAL_COUNT}q", hard_bank.read_bytes())
    before = unpack_checkpoint(previous / "checkpoint.bin")
    saved = unpack_checkpoint(latest / "checkpoint.bin")
    choices = unpack(f"<{PHYSICAL_COUNT}I", (latest / "offer-choices.bin").read_bytes())
    level, *_ = group(previous)
    score, size, hits, coefficients = group(latest)
    weight = score-944
    previous_weight = level-944

    def residual(s, m):
        return 33065-s+944*m

    def hard(z, row):
        return z*row[0] if z>=0 else -z*row[1]

    def marked(row, m, up):
        return row[2+2*m+(not up)]

    def rounded(value, j):
        return ceildiv(value*coefficients[j][value>=0], Q)

    def child(s, m, up, compact):
        old = before[s]
        if m<4:
            return marked(old, m, up)
        end = residual(s, 3)
        target = residual(s, m)
        bound = marked(old, 3, up)+hard((1 if up else -1)*(target-end), old)
        if up:
            full = previous_weight*original[s]
            bound = min(bound, full+hard(target-previous_weight, old))
            if not compact:
                if end>0:
                    bound = min(bound, ceildiv(target*marked(old, 3, True), end))
                if end<target<previous_weight:
                    bound = min(bound, ceildiv((previous_weight-target)*marked(old, 3, True)
                                               +(target-end)*full, previous_weight-end))
        return bound

    def translated(s, target, up):
        row = before[s]
        choices = [marked(row, m, up)+hard((1 if up else -1)*(target-residual(s, m)), row)
                   for m in range(min(4, s//level))]
        if not up:
            choices.append(min(0, hard(-target, row)))
        return min(choices)

    def candidate(s, m, up, code, compact):
        raw = residual(s, m)
        if code==0:
            return marked(saved[s], m-1, up)+hard(944 if up else -944, saved[s])
        if code==1:
            return (weight*original[s]+hard(raw-weight, saved[s])) if up else hard(-raw, saved[s])
        if 2<=code<=7:
            degree = code-2
            fee = marked(before[s], m, up)
            for j in range(1, degree+1):
                fee += rounded(child(s+j*score, m+j, up != bool(j%2), compact), j)
            if degree<size and raw<(degree+1)*weight:
                extra = degree+1
                location = s+extra*score
                fee += (extra*weight-raw)*rounded(before[location][0] if location<PHYSICAL_COUNT else 0, extra)
            return fee
        if code==8:
            old = translated(s+score, min(hits*(raw-weight), raw), False)
            return marked(before[s], m, True)+ceildiv(rounded(old, 1), hits)
        if code in (9,10):
            root = code-7
            first = min(raw, (raw-weight)*(root+1)//2)
            count = 2 if first==0 else min(hits,max(2,raw*(root+1)//first))
            second = ceildiv(root*max(0,2*first*count-raw*(root+1)),count*(count-1))
            one = rounded(translated(s+score,first,False),1)
            two = rounded(translated(s+2*score,second,True),2)
            return marked(before[s],m,True)+ceildiv(2*one,root+1)+ceildiv(2*two,root*(root+1))
        raise ValueError(f"unhandled offer code {code}")

    return before, saved, choices, level, score, size, hits, coefficients, candidate


def replay(hard_bank, previous, latest):
    _, saved, choices, level, score, size, hits, _, candidate = route_inputs(hard_bank,previous,latest)
    print(f"score {score}, previous {level}, group size {size}, occupancy {hits}")
    for m in range(4):
        start = (m+1)*score
        for up in (True,False):
            shift = 4*(2*m+(not up))
            route = [(word>>shift)%16 for word in choices[start:]]
            intervals = []
            point = start
            for code, entries in groupby(route):
                end = point+sum(1 for _ in entries)
                intervals.append((point,end,code))
                point = end
            maximum = (0,0)
            changed = 0
            for s, code in enumerate(route,start):
                exact = saved[s][2+2*m+(not up)]
                replayed = candidate(s,m,up,code,False)
                if exact!=replayed:
                    raise ValueError(f"native offer mismatch at {s}, channel {m}, upper {up}: {exact} versus {replayed}")
                loss = candidate(s,m,up,code,True)-exact
                changed += loss!=0
                maximum = max(maximum,(loss,s))
            print(f"channel {m}, upper {up}, {len(intervals)} intervals, compact change {changed}, max {maximum}")
            print(intervals)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("hard_bank", type=Path)
    parser.add_argument("previous", type=Path)
    parser.add_argument("latest", type=Path)
    args = parser.parse_args()
    replay(args.hard_bank, args.previous, args.latest)


if __name__ == "__main__":
    main()
