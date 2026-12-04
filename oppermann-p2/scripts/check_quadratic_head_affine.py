#!/usr/bin/env python3
"""Verify the stock64 head budgets with shared physical affine bounds."""

import argparse
from bisect import bisect_right
from collections import defaultdict
from dataclasses import dataclass
from itertools import islice
from pathlib import Path
from struct import Struct, iter_unpack
import subprocess

from check_quadratic_affine_witnesses import ORDINARY, WITNESS, archived_prefix, marked_cost, quote
from gen_joint_implicit_centered import centered_term, rounded_up
from gen_quadratic_rebate800_wide_head import columns


STOCK = ORDINARY/'affine-path-scout/stock64'
FIRST = 1600
REPLACEMENT = 5633
PRECISION = 10**12
LOWER = 44000


@dataclass(frozen=True)
class Chord:
    stage: int
    first: int
    last: int
    hard: int
    mark: int
    hard_step: int
    mark_step: int

    @property
    def denominator(self):
        return max(1,self.last-self.first)

    def fee_pair(self, address, width, height):
        slope = self.mark_step+width*self.hard_step
        numerator = self.mark+width*self.hard+(address-self.first)*slope
        denominator = self.denominator*height
        return rounded_up(numerator,denominator), rounded_up(slope,denominator)


def hull_chords(physical, panel_width):
    points = {}
    chords = []
    for stage, values in sorted(physical.items()):
        panels = defaultdict(list)
        origin = min(values)
        for address,(hard,mark) in sorted(values.items()):
            panels[(address-origin)//panel_width].append((address,hard,mark))
        for panel in panels.values():
            first,hard,mark = panel[0]
            last,last_hard,last_mark = panel[-1]
            denominator = max(1,last-first)
            hard_step, mark_step = last_hard-hard,last_mark-mark
            hard_cap = max(denominator*h-(address-first)*hard_step for address,h,_ in panel)
            mark_cap = max(denominator*m-(address-first)*mark_step for address,_,m in panel)
            line = Chord(stage,first,last,hard_cap,mark_cap,hard_step,mark_step)
            chords.append(line)
            for address,_,_ in panel:
                points[stage,address] = line
    return points, chords


def head_input(stock, rows, levels):
    data = subprocess.check_output(['zstd','-qd','-c',stock/'head-witnesses.bin.zst'])
    n,first,split = Struct('<IHH').unpack_from(data)
    if (n,first,split) != (len(rows),FIRST,max(8193,levels[-1])):
        raise ValueError('unexpected head tape dimensions')
    position, physical, all_routes, all_fees = 8,defaultdict(dict),[],[]
    for lo,hi,*_ in rows:
        if Struct('<HH').unpack_from(data,position) != (lo,hi):
            raise ValueError('head row order differs from the cover')
        begin = position+4
        end = begin+(split-FIRST)*WITNESS.size
        routes, fees = [], []
        for k,(stage,offset,hard,mark) in enumerate(
                WITNESS.iter_unpack(data[begin+(REPLACEMENT-FIRST)*WITNESS.size:end]),REPLACEMENT):
            if offset != 0 or stage != bisect_right(levels,k)-1:
                raise ValueError('expected the latest eligible state at zero offset')
            address = 33537-lo+k
            old = physical[stage].setdefault(address,(hard,mark))
            if old != (hard,mark):
                raise ValueError('inconsistent shared point')
            routes.append((stage,address))
            fees.append(quote((stage,offset,hard,mark),levels,k,address,hi-lo,hi))
        if len(routes) != split-REPLACEMENT:
            raise ValueError('short head tape')
        all_routes.append(routes)
        all_fees.append(fees)
        position = end
    if position != len(data):
        raise ValueError('unexpected trailing head data')
    return physical, all_routes, all_fees, split


def fee_runs(lo, hi, routes, points):
    height, width = hi-400,hi-lo
    runs = []
    previous = None
    for k, key in enumerate(routes,REPLACEMENT):
        point = points[key]
        if point == previous:
            runs[-1][1] += 1
        else:
            stage,address = key
            first_score = 3201+4*(stage-1312) if stage < 2112 else 6401+8*(stage-2112)
            first_address = max(33537-lo+first_score,point.first)
            if first_address != address:
                raise ValueError('stage and panel breaks do not reproduce the first row address')
            first, step = point.fee_pair(first_address,width,height)
            runs.append([k,1,first,step])
        previous = point
    return runs


def main_mass(first, last, fee, step):
    count = last-first+1
    s1 = count*(count-1)//2
    s2 = count*(count-1)*(2*count-1)//6
    a,b = first,last
    intercept = 6*a*a*b*b-3*a**3+2*b*b
    decrease = 6*a*a*b
    denominator = 6*a**3*b*b
    total = fee*intercept*count+(step*intercept-fee*decrease)*s1-step*decrease*s2
    return rounded_up(total,denominator)+count-1


def upper_ticks(score, first=None):
    exponent = (score if first is None else first)//256
    return min(66_000_000,21_100_000+rounded_up(4*69315*score*PRECISION,1_280_000_000 << exponent))


def variation(fee, following, k):
    return (rounded_up(max(0,fee-following)*upper_ticks(k+1),PRECISION)
            + rounded_up(max(0,following-fee),LOWER))


def grouped_debit(runs, previous, following):
    debit = variation(previous,runs[0][2],REPLACEMENT-1)
    next_anchors = [r[2] for r in runs[1:]]+[following]
    for (first,count,fee,step), after in zip(runs,next_anchors,strict=True):
        last = first+count-1
        debit += main_mass(first,last,fee,step)+variation(fee+step*(count-1),after,last)
        per_step = rounded_up(step,LOWER) if step >= 0 else rounded_up(-step*upper_ticks(last,first+1),PRECISION)
        debit += (count-1)*per_step
    return debit


def exact_changed_debit(fees, previous, next_fee):
    prices = [previous,*fees,next_fee]
    debit = variation(previous,fees[0],REPLACEMENT-1)
    for i, fee in enumerate(fees, 1):
        k = REPLACEMENT+i-1
        debit += rounded_up(fee*(6*k*k-3*k+2),6*k**3)+variation(fee,prices[i+1],k)
    return debit


def exact_prefix_charges(fees, masses):
    scale = 2**70
    low = sum(rounded_up(f*mass,scale) for f,mass in zip(fees[:1216],masses[:1216],strict=True))
    middle = sum(rounded_up(max(fees[i:i+4])*mass,scale)
                 for i,mass in zip(range(1216,1600,4),masses[1216:],strict=True))
    centered = marked_cost(fees,masses,LOWER)-low-middle-variation(fees[-1],0,REPLACEMENT-1)
    return low,middle,centered


def emit(path, rows):
    path.write_text(''.join('\t'.join(map(str,r))+'\n' for r in rows))


def check(stock, panel_width, output):
    rows = [tuple(map(int,l.split())) for l in (stock/'cover99.tsv').read_text().splitlines()]
    budgets = [tuple(map(int,l.split())) for l in (stock/'tail-budgets.tsv').read_text().splitlines()]
    levels = [k for k, in iter_unpack('<H',(stock/'stage-levels.bin').read_bytes()[4:])]
    physical,routes,direct,split = head_input(stock,rows,levels)
    points,chords = hull_chords(physical,panel_width)
    prefix_columns = list(islice(columns((ORDINARY/'affine-head-bands.bin').read_bytes()),REPLACEMENT-FIRST))
    masses = [int.from_bytes(m,'little') for m, in iter_unpack(
        '16s',(ORDINARY.parent.parent/'head-chords/bank-masses.bin').read_bytes())]
    tail = (stock/'common-tail.bin').read_bytes()
    tail_first,tail_last = Struct('<HH').unpack_from(tail)
    records, prefixes, exact, run_count, max_guard = [],[],[],0,0
    for row,route,original,budget in zip(rows,routes,direct,budgets,strict=True):
        lo,hi,gross,square,*_ = row
        _,_,tail_cap,head_allowance,initial_reserve = budget
        if gross-square-tail_cap-head_allowance != initial_reserve:
            raise ValueError('tail budget belongs to a different row')
        early,_ = archived_prefix(lo,hi,prefix_columns)
        query = 33537-lo+split
        if not tail_first <= query < tail_last:
            raise ValueError('head/tail seam outside common route')
        next_fee = quote(WITNESS.unpack_from(tail,4+(query-tail_first)*WITNESS.size),levels,
                         split,query,hi-lo,hi)
        full_exact_head = marked_cost(early+original+[next_fee],masses,LOWER)
        full_exact_head -= centered_term(split,next_fee,0)
        # Remove the old seam variation from the prefix and account for the new one once.
        low,middle,centered = exact_prefix_charges(early,masses)
        unchanged = low+middle+centered
        if unchanged != full_exact_head-exact_changed_debit(original,early[-1],next_fee):
            raise ValueError('the prefix subtotal must exclude only the variable seam')
        if full_exact_head != head_allowance:
            raise ValueError(f'exact head debit differs from expected allowance at {(lo,hi)}')
        runs = fee_runs(lo,hi,route,points)
        prices = [fee+i*step for _,count,fee,step in runs for i in range(count)]
        if any(new < old for new,old in zip(prices,original,strict=True)):
            raise ValueError(f'affine fee fell below a direct bound at {(lo,hi)}')
        grouped = grouped_debit(runs,early[-1],next_fee)
        termwise = exact_changed_debit(prices,early[-1],next_fee)
        guard = grouped-termwise
        if guard < 0:
            raise ValueError(f'grouped sums fell below termwise sums at {(lo,hi)}')
        debit = unchanged+grouped
        records.append((lo,hi,gross,square,tail_cap,head_allowance,debit,gross-square-tail_cap-debit))
        seam = variation(early[-1],prices[0],REPLACEMENT-1)
        prefixes.append((lo,hi,low,middle,centered,early[-1],prices[0],seam,grouped-seam,debit))
        exact.append((lo,hi,unchanged,early[-1],prices[0],seam,termwise-seam,unchanged+termwise))
        max_guard = max(max_guard,guard)
        run_count += len(runs)
    weakest = min(records,key=lambda r:r[-1])
    print(f'{len(records)} rows, {len(physical)} stages, {len(points)} physical points, {len(chords)} chords, '
          f'{run_count} fee blocks, max rounding/mass guard {max_guard}, minimum {weakest}')
    if output is not None:
        output.mkdir(parents=True,exist_ok=True)
        emit(output/'head-budgets.tsv',records)
        emit(output/'head-chords.tsv',((c.stage,c.first,c.last,c.hard,c.mark,c.hard_step,c.mark_step) for c in chords))
        emit(output/'prefix-seam.tsv',prefixes)
        emit(output/'exact-head.tsv',exact)
    return weakest[-1] > 0


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stock',type=Path,default=STOCK)
    parser.add_argument('--panel-width',type=int,default=192)
    parser.add_argument('--output',type=Path)
    args = parser.parse_args()
    if args.panel_width <= 0:
        parser.error('panel width must be positive')
    raise SystemExit(not check(args.stock,args.panel_width,args.output))
