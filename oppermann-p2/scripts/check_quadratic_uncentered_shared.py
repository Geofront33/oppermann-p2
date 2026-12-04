#!/usr/bin/env python3
"""Reprice a compressed tail using the absolute Abel error and two shared moments."""

import argparse
from array import array
from fractions import Fraction
import json
from pathlib import Path
from sys import byteorder

from check_quadratic_compressed_shared import (FIRST, LAST, TAIL_START, TAPE_BASE, TAPE_LENGTH, WIDTH,
                                              moment_price, old_endpoint, read_words, rounded_up,
                                              row_charges, suffix_moments)
from check_quadratic_head_chords import CENTERED, LOW, MIDDLE, SEAM, SIZE, chord_quote, correction_table, load_heads


NUMERATOR = (128 * 100000)**3
DENOMINATOR = 5 * 69314**3
SHIFT = LAST - WIDTH - FIRST
SCALE = 10**18


def variation_endpoints(raw):
    endpoints = [(0, 0)] * (len(raw) + 1)
    following = 0
    for j in reversed(range(len(raw))):
        jump = abs(following - raw[j])
        a = TAPE_BASE + j + 1
        early, late = endpoints[j+1]
        endpoints[j] = (early + rounded_up(jump*SCALE, a**3),
                        late + rounded_up(jump*SCALE, (a+SHIFT)**3))
        following = raw[j]
    return endpoints


def bin_charge(k, price, after):
    return rounded_up(price*(6*k*k-3*k+2), 6*k**3) + old_endpoint(abs(after-price), k+1)


def head_charge(fees, stop=TAIL_START):
    total = old_endpoint(fees[3200-1600], 3200)
    for k in range(3200, stop):
        price, after = fees[k-1600:k-1598]
        total += bin_charge(k, price, after)
    return total


def reprice(source, cut):
    raw = read_words(source/'shared-compressed-tail.bin')
    prices = read_words(source/'compressed-fees.bin')
    basis = [tuple(map(int, line.split()[1:])) for line in (source/'budgets.log').read_text().splitlines()
             if line.startswith('basis ')]
    if len(raw) != TAPE_LENGTH or min(raw) < 0 or [r[0] for r in basis] != list(range(FIRST,LAST,WIDTH)):
        raise ValueError('incomplete bridge inputs')
    if not SHIFT < cut < TAPE_LENGTH:
        raise ValueError('panel cut must be in every shared tail')
    moments = suffix_moments(raw)
    variation = variation_endpoints(raw)
    offset = 0
    rows = []
    for lo, gross, square, original in basis:
        hi = lo+WIDTH
        trim = hi-472
        fees = prices[offset:offset+trim-1600]
        offset += len(fees)
        start = LAST-WIDTH-lo
        shift = lo-FIRST
        count = TAPE_LENGTH-start
        if fees[TAIL_START-1600:] != array('q', (rounded_up(word, trim) for word in raw[start:])):
            raise ValueError(f'shared raw tail does not reproduce row {lo}')
        low, _, _ = row_charges(fees, trim, original)
        early = head_charge(fees)
        main = moment_price(moments,start,cut,shift) + moment_price(moments,cut,TAPE_LENGTH,shift)
        left,right = variation[start]
        error = Fraction(NUMERATOR*((SHIFT-shift)*left+shift*right), DENOMINATOR*SHIFT*SCALE)
        rounding = Fraction(count,TAIL_START) + Fraction(NUMERATOR*count,DENOMINATOR*(TAIL_START+1)**3)
        price = (main+error)/trim+rounding
        tail = rounded_up(price.numerator,price.denominator)+2*count
        actual = original-low-early
        if tail < actual:
            raise ValueError(f'shared tail price misses row {lo}')
        rows.append((lo,hi,gross,square,low,early,actual,tail,gross-square-low-early-tail))
    if offset != len(prices):
        raise ValueError('unexpected extra price words')
    return rows


def check_head_chord(source, mass_file, budgets, output):
    head = load_heads(source/'compressed-fees.bin')
    data = mass_file.read_bytes()
    low_count = MIDDLE-LOW
    if len(data) != 16*(low_count+96):
        raise ValueError('incorrect checked head-mass tape length')
    masses = [int.from_bytes(data[i:i+16], 'little') for i in range(0,len(data),16)]

    def prefix(fees):
        low = sum(rounded_up(x*mass, 2**70) for x,mass in zip(fees[:low_count],masses[:low_count],strict=True))
        middle = sum(rounded_up(max(fees[j:j+4])*mass, 2**70) for j,mass in
                     zip(range(low_count,CENTERED-LOW,4),masses[low_count:],strict=True))
        return low+middle+head_charge(fees,SEAM)

    span = len(head)-1
    correction = correction_table(head,0,span)
    ends = (prefix(head[0]),prefix(head[-1]))
    extra = prefix(correction)
    results = []
    for i,(fees,budget) in enumerate(zip(head,budgets,strict=True)):
        lo,hi,gross,square,low,early,_,tail,_ = budget
        actual = prefix(fees)
        if actual+bin_charge(SEAM,fees[SIZE-1],fees[SIZE]) != low+early:
            raise ValueError(f'checked head masses disagree with native accounting at {lo}')
        if i in (0,span):
            bound, seam = ends[int(i==span)],fees[SIZE-1]
        else:
            bound = chord_quote(*ends,i,span)+extra+32576
            seam = chord_quote(head[0][SIZE-1],head[-1][SIZE-1],i,span)+correction[-1]
        seam_cost = bin_charge(SEAM,seam,fees[SIZE])
        if actual>bound:
            raise ValueError(f'head chord misses the prefix of row {lo}')
        results.append((lo,hi,bound,seam_cost,tail,gross-square-bound-seam_cost-tail))
    worst = min(results,key=lambda row: row[-1])
    output.mkdir(parents=True,exist_ok=True)
    words = array('q', [*head[0][:SIZE],*head[-1][:SIZE],*correction])
    if byteorder != 'little':
        words.byteswap()
    (output/'head-chord.bin').write_bytes(words.tobytes())
    (output/'row-budget.tsv').write_text(''.join('\t'.join(map(str,row))+'\n' for row in results))
    report = dict(words=len(words), endpoint_costs=ends, correction_cost=extra, worst_row=worst)
    (output/'head-chord-summary.json').write_text(json.dumps(report,indent=2)+'\n')
    print(f'Single head chord with {len(words)} words, minimum {worst[-1]} at [{worst[0]}, {worst[1]}].')
    return worst[-1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('--cut', type=int, default=10000)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--head-masses', type=Path)
    parser.add_argument('--head-output', type=Path)
    args = parser.parse_args()
    if (args.head_masses is None) != (args.head_output is None):
        parser.error('--head-masses and --head-output must be used together')
    rows = reprice(args.source,args.cut-TAPE_BASE)
    worst = min(rows,key=lambda row: row[-1])
    print(f'{len(rows)} rows, minimum {worst[-1]} at [{worst[0]}, {worst[1]}].')
    if args.output:
        args.output.write_text(''.join('\t'.join(map(str,row))+'\n' for row in rows))
    head = check_head_chord(args.source,args.head_masses,rows,args.head_output) if args.head_masses else worst[-1]
    if min(head,worst[-1]) <= 0:
        raise SystemExit(1)


if __name__=='__main__':
    main()
