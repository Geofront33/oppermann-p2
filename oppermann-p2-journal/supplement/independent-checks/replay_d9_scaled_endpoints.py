#!/usr/bin/env python3
"""Read and recompute D9 bands 93–105, including scaled panel and direct height margins."""
import argparse
import csv
from pathlib import Path
import re
from replay_d9_integer_endpoints import FIELDS, Q, ceil, margin, open_lanes, values

HEIGHTS = (829,836,843,851,861,871,882,892,902,906,911,916,921,926)
ENDPOINT = re.compile(r'theorem\s+(\w*endpoint\w*)\s*:\s*\(\(\((rough(?:At)?|newRough)(\s*\d+)\s*\*initialWord\s+\(4\*(\d+)\)\s+(\d+)/scale:ℕ\):ℤ\)\s*-\s*\(\((\d+)\+(\d+)\+(?:top|markAt|newTop|upperMark|upper)(\s*\d+):ℕ\):ℤ\)-\(\((\d+):ℕ\):ℤ\)\+\(\((\d+):ℕ\):ℤ\)\)\s*=\s*(\d+)\s*:=\s*by')
DIRECT = re.compile(r'theorem positive_height \{h : ℕ\} \(first : (\d+)≤\s*h\) \(last : h<(\d+)\) :\s*\(0:ℤ\) < \(\(rough h\*initialWord \(4\*\(h\+1\)\) (\d+)/scale:ℕ\):ℤ\) -\s*\(\((\d+)\+spatialLimit h\+top h:ℕ\):ℤ\) - dyadicSquareDebit \(4\*h\) (\d+) scale\+(\d+)\s*:= by')


def square(height,z):
    near=2**(z//4)-1
    far=2**(height//6)
    return ceil(31*z*Q*(far+2*near),50*near*far)


def parse_direct(band,path,lanes,split,expected_first=None):
    src=path.read_text()
    a,b,y,h,z,f=map(int,DIRECT.search(src).groups())
    spatial=int(re.search(r'def spatialLimit \(h : ℕ\) : ℕ := (\d+)',src)[1])
    for i in range(a,b):
        rough,top=values(lanes,z,i,y,split)
        r=dict(zip(FIELDS[:-1],(band,path.name,'positive_height',i,i+1,z,y,split,rough,top,h,spatial,square(i,z),f),strict=True))
        r['margin']=margin(r)
        if r['margin']<=0 or (i==a and expected_first is not None and r['margin']!=expected_first):
            raise ValueError(f'Invalid direct margin: {r}')
        yield r


def parse_endpoints(band,path,lanes,z,split):
    text=path.read_text()
    for theorem,roughFn,a,b,y,h,s,ta,sq,f,expected in ENDPOINT.findall(text):
        a,b,y,h,s,ta,sq,f,expected=map(int,(a,b,y,h,s,ta,sq,f,expected))
        if ta!=a or not re.search(r'\brw \['+theorem+r'\]',text):
            raise ValueError(f'Unlinked endpoint {path.name}/{theorem}')
        rough,top=values(lanes,z,a,y,split)
        r=dict(zip(FIELDS,(band,path.name,theorem,a,b,z,y,split,rough,top,h,s,sq,f,expected),strict=True))
        if margin(r)!=expected or expected<=0:
            raise ValueError(f'{path.name}/{theorem}: {margin(r)} != {expected}')
        yield r


def extract(root,lanes):
    for band in range(93,106):
        first,past=HEIGHTS[band-93:band-91]
        start=901 if band==101 else first
        nums=root/f'D9TerminalNumbers{start}.lean'
        base=root/f'D9CoarseVerified{start}.lean'
        split=int(re.search(r'def top \(h : ℕ\) : ℕ := topRead topLane \d+ h \d+ (\d+)',nums.read_text())[1])
        z=int(re.search(r'open HalfTable\.Packed\.TerminalCutoff(\d+)',base.read_text())[1])
        if band==93 or band>=101:
            expected=None
            if band==101:
                expected=int(re.search(r'\+131776367502 = (\d+) := by',base.read_text())[1])
            yield from parse_direct(band,nums,lanes,split,expected)
        if band==93:
            names=('D9CoarseExtended829','D9CoarseScaled829','D9CoarseRefund835')
        elif band<=100:
            names=(base.stem,f'D9CoarseScaled{start}')
        else:
            names=()
        for name in names:
            yield from parse_endpoints(band,root/(name+'.lean'),lanes,z,split)


def check(rows):
    for band in range(93,106):
        first,past=HEIGHTS[band-93:band-91]
        rr=sorted((r for r in rows if int(r['band'])==band),key=lambda r:int(r['first']))
        prev=901 if band==101 else first
        for r in rr:
            if int(r['first'])!=prev or int(r['margin'])<=0 or margin(r)!=int(r['margin']):
                raise ValueError(f'Invalid or uncovered panel: {r}')
            prev=int(r['past'])
        if prev!=past:
            raise ValueError(f'Band {band} ended at {prev}, expected {past}')
    print(f'13 bands, {len(rows)} exact positive integer margins; minimum {min(int(r["margin"]) for r in rows)}')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('input',type=Path)
    p.add_argument('--lanes',type=Path)
    p.add_argument('--export',type=Path)
    args=p.parse_args()
    if args.lanes:
        with open_lanes(args.lanes) as lanes:rows=list(extract(args.input,lanes))
    else:
        with args.input.open(newline='') as f:rows=list(csv.DictReader(f,delimiter='\t'))
    check(rows)
    if args.export:
        with args.export.open('w',newline='') as f:
            w=csv.DictWriter(f,fieldnames=FIELDS,delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(rows)


if __name__=='__main__':main()
