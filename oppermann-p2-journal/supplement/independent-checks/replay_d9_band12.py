#!/usr/bin/env python3
"""Recompute the active band 12 margin from its two parity rows."""
import argparse
import csv
from fractions import Fraction
from pathlib import Path
import re

FIELDS = 'band parity base_score trim0 rough mark_first mark_last mark_step refund_first refund_span chord_first chord_last slack theorem_floor'.split()


def integers(pattern, text):
    return tuple(map(int, re.search(pattern,text).groups()))


def extract(path):
    gross = (path/'PhysicalGross.lean').read_text()
    marked = (path/'PhysicalMark.lean').read_text()
    pair = (path/'PhysicalPair.lean').read_text()
    chord = (path/'Endpoint.lean').read_text()
    signed = (path/'SignedEndpoints.lean').read_text()
    frozen = integers(r'def frozenRough[^\n]+then (\d+) else (\d+)',gross)
    markers = integers(r'then \(1-r\)\*(\d+)\+r\*(\d+)\+(\d+)\*\(trim k-979:ℕ\)\s*else \(1-r\)\*(\d+)\+r\*(\d+)\+(\d+)',marked)
    refunds = integers(r'physicalPairLower k = \(1\+\(4\*\(trim k-979\):ℕ\)/\((\d+)\+4\*.*?then (\d+) else (\d+)',pair.replace('\n',' '))
    endpoints = integers(r'def analyticChord.*?then \(1-r\)\*(\d+)\+r\*(\d+)\s*else \(1-r\)\*(\d+)\+r\*(\d+)',chord.replace('\n',' '))
    floor, = integers(r'theorem endpoint_margin_floor[^\n]*:\s*\((\d+):ℝ\)', chord)
    slack, = integers(r'apply of_four_endpoints signedNetModel (\d+)', signed)
    for p in (0,1):
        yield dict(zip(FIELDS, (12,p,2000+p,979,frozen[p],*markers[3*p:3*p+3],refunds[1+p],refunds[0]+4*p,*endpoints[2*p:2*p+2],slack,floor),strict=True))


def replay(rows):
    output=[]
    for record in rows:
        r={k:int(v) for k,v in record.items()}
        for j in range(4):
            score,trim = r['base_score']+2*j,r['trim0']+j
            x = Fraction(j,3)
            gross = r['rough']*(3*trim-score-1)-2*trim
            marked = (1-x)*r['mark_first']+x*r['mark_last']+j*r['mark_step']
            refund = (1+Fraction(4*j,r['refund_span']))*r['trim0']*r['refund_first']-3840*trim
            chord = (1-x)*r['chord_first']+x*r['chord_last']
            clear_margin = gross-marked+refund-4*trim-chord
            margin = clear_margin/trim
            if margin < r['theorem_floor'] or margin <= r['slack']:
                raise ValueError(f'Band 12 failed at score {score}')
            output.append((score,margin//1,margin//1-r['slack']))
    if sorted(score for score,*_ in output) != list(range(2000,2008)):
        raise ValueError('Wrong band 12 score coverage')
    return sorted(output)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input',type=Path);parser.add_argument('--export',type=Path)
    args=parser.parse_args()
    if args.input.is_dir():rows=list(extract(args.input))
    else:
        with args.input.open(newline='') as f:rows=list(csv.DictReader(f,delimiter='\t'))
    print('score\tmargin_floor_before_slack\tmargin_floor_after_slack')
    for row in replay(rows):
        print(*row, sep='\t')
    if args.export:
        with args.export.open('w',newline='') as f:
            w=csv.DictWriter(f,fieldnames=FIELDS,delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(rows)


if __name__=='__main__':main()
