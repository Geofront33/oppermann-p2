#!/usr/bin/env python3
"""Upper-bound the existing stock64 prefix fees by shared affine cost coefficients."""

import argparse
from collections import Counter
from itertools import islice
from pathlib import Path
from struct import iter_unpack
import subprocess

from check_quadratic_head_affine import ORDINARY, PRECISION, STOCK, emit, rounded_up, upper_ticks
from gen_quadratic_rebate800_wide_head import columns


BANK_SCALE = 2**70
SCALE = BANK_SCALE*PRECISION*12001*44000
FIRST = 1600
LAST = 5632
SIZE = LAST-FIRST+1


class Costs:
    def __init__(self, rows):
        self.constant = [0]*(rows+1)
        self.reciprocal = [0]*(rows+1)
        self.rounding = 0
        self.fee_error = 0
        self.runs = Counter()

    def add(self, section, points, weight):
        self.fee_error += weight
        self.rounding += 1
        spans = []
        for i,(hard,intercept) in enumerate(points):
            if not spans or spans[-1][1:] != (hard,intercept):
                spans.append((i,hard,intercept))
        self.runs[section] += len(spans)
        for (lo,hard,intercept),(hi,_,_) in zip(spans,spans[1:]+[(len(points),0,0)],strict=True):
            self.constant[lo] += hard*weight
            self.constant[hi] -= hard*weight
            self.reciprocal[lo] += intercept*weight
            self.reciprocal[hi] -= intercept*weight


def budget(stock, output):
    receipts = stock/'head-affine192'
    rows = [tuple(map(int,l.split())) for l in (receipts/'prefix-seam.tsv').read_text().splitlines()]
    reserves = [int(l.split()[-1]) for l in (receipts/'head-budgets.tsv').read_text().splitlines()]
    heights = [hi-400 for _,hi,*_ in rows]
    packed = subprocess.check_output(['zstd','-qd','-c',stock/'prefix-indices.bin.zst'])
    indices = [i for i, in iter_unpack('<H',packed)]
    if len(indices) != len(rows)*SIZE:
        raise ValueError('unexpected archived prefix selection count')
    masses = [int.from_bytes(m,'little') for m, in iter_unpack(
        '16s',(ORDINARY.parent.parent/'head-chords/bank-masses.bin').read_bytes())]
    head = columns((ORDINARY/'affine-head-bands.bin').read_bytes())
    costs, quartet, centered_fees = Costs(len(rows)),[],{}
    before = None
    for k,points in islice(head,SIZE):
        selected = [points[indices[i*SIZE+k-FIRST]] for i in range(len(rows))]
        affine = [(hard,mark+(address-33137-k)*hard) for address,hard,mark in selected]
        numerators = [hard*y+intercept for y,(hard,intercept) in zip(heights,affine,strict=True)]
        if min(numerators) < 0:
            raise ValueError(f'negative archived quote at {k}')
        if k < 2816:
            costs.add('low',affine,masses[k-FIRST]*(SCALE//BANK_SCALE))
        elif k < 3200:
            quartet.append(affine)
            if len(quartet) == 4:
                maxima = [max((p[i] for p in quartet),key=lambda q:q[0]*y+q[1])
                          for i,y in enumerate(heights)]
                costs.add('middle',maxima,masses[1216+(k-2816)//4]*(SCALE//BANK_SCALE))
                quartet = []
        else:
            weight = rounded_up(SCALE*(6*k*k-3*k+2),6*k**3)
            costs.add('centered',affine,weight)
            if before is not None and any(x < y for x,y in zip(before,numerators,strict=True)):
                raise ValueError(f'archived fee increased at {k}')
            before = numerators
            centered_fees[k] = [rounded_up(v,y) for v,y in zip(numerators,heights,strict=True)]
    if before is None or LAST not in centered_fees:
        raise ValueError('incomplete archived prefix selection')
    # The first tick regime ends at k+1=3583. Above it, shorter slabs
    # track the falling part of the analytic error bound.
    cut = [3200,*range(3583,LAST,128),LAST]
    variation_bands = [(a,b,max(50_000_000 if k < 3584 else upper_ticks(k) for k in range(a+1,b+1)))
                       for a,b in zip(cut,cut[1:])]
    affine_a = affine_b = 0
    result = []
    for i,(row,y,reserve) in enumerate(zip(rows,heights,reserves,strict=True)):
        lo,hi,low,middle,centered,*_ = row
        affine_a += costs.constant[i]
        affine_b += costs.reciprocal[i]
        main = rounded_up((affine_a+costs.fee_error)*y+affine_b,SCALE*y)+costs.rounding
        variation = sum(rounded_up((centered_fees[a][i]-centered_fees[b][i])*cap,PRECISION)+b-a-1
                        for a,b,cap in variation_bands)
        exact = low+middle+centered
        increase = main+variation-exact
        if increase < 0:
            raise ValueError('grouped prefix bound below exact charge')
        result.append((lo,hi,affine_a,affine_b,main,variation,exact,increase,reserve-increase))
    if output is not None:
        emit(output,result)
    print(f'{len(result)} rows, {sum(costs.runs.values())} affine principal runs, {len(variation_bands)} '
          f'variation slabs, cost increase {min(r[-2] for r in result)}..{max(r[-2] for r in result)}, '
          f'minimum combined margin {min(r[-1] for r in result)}')
    return all(r[-1] > 0 for r in result)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stock',type=Path,default=STOCK)
    parser.add_argument('--output',type=Path)
    args = parser.parse_args()
    raise SystemExit(not budget(args.stock,args.output))
