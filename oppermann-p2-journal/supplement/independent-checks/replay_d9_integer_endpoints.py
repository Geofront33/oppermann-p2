#!/usr/bin/env python3
"""Read active coarse endpoint inputs, then recompute exact signed margins."""
import argparse
import csv
from contextlib import contextmanager
import mmap
from pathlib import Path
import re
import struct

Q = 1 << 43
WIDTH = 28913
ORIGIN = 212
ENDPOINT = re.compile(r'theorem\s+(endpoint\w+)\s*:\s*\(\(\(rough\s+(\d+)\*initialWord\s+\(4\*(\d+)\)\s+(\d+)/scale:ℕ\):ℤ\)\s*-\s*\(\((\d+)\+(\d+)\+top\s+(\d+):ℕ\):ℤ\)-\(\((\d+):ℕ\):ℤ\)\+\(\((\d+):ℕ\):ℤ\)\)\s*=\s*(\d+)\s*:=\s*by')
FIELDS = 'band source theorem first past z Y split rough top harmonic spatial square refund margin'.split()
HEIGHTS = (789, 799, 809, 810, 817, 824, 830)
BANDS = dict(zip(range(87, 93), zip(HEIGHTS, HEIGHTS[1:])))


def ceil(n, d):
    return (n + d - 1) // d


def quarter_weight(q, y):
    mass = ceil(Q, q) - Q // (2 * q**2) + ceil(Q, 3 * q**3) + ceil(650 * Q, (69*q//400)**5)
    return min(ceil(ceil(Q*(y-q), y)*mass,Q),mass-Q//y)


@contextmanager
def open_lanes(path):
    with path.open('rb') as raw,mmap.mmap(raw.fileno(),0,access=mmap.ACCESS_READ) as mm:
        if len(mm) % (2*8*WIDTH):
            raise ValueError('D3 flat lane size must be a multiple of its pair stride')
        def get(z,upper,offset):
            if not (ORIGIN<=z<ORIGIN+len(mm)//(2*8*WIDTH) and 0<=offset<WIDTH):
                raise ValueError(f'Uncovered D3 cell: {(z,upper,offset)}')
            return struct.unpack_from('<Q', mm, 8*((2*(z-ORIGIN)+1-int(upper))*WIDTH+offset))[0]
        yield get


def values(lanes, z, a, y, split):
    off = 2*(14432-4*a)+16
    rough = Q-lanes(z,False,off)
    top = sum(ceil(quarter_weight(q,y)*(Q+lanes(z,True,off+4*(q+1))),Q) for q in range(4*split,y))
    return rough, top


def margin(r):
    initial = Q * (3*int(r['Y']) - 4*int(r['past'])) // int(r['Y'])
    gross = int(r['rough']) * initial // Q
    return gross-int(r['top'])-int(r['harmonic'])-int(r['spatial'])-int(r['square'])+int(r['refund'])


def extract(root, lanes):
    for band, (start, stop) in BANDS.items():
        module = root/f'D9CoarseVerified{start}.lean'
        text = module.read_text()
        nums=(root/f'D9TerminalNumbers{start}.lean').read_text()
        z = int(re.search(r'open HalfTable\.Packed\.TerminalCutoff(\d+)',text)[1])
        declared_y,split = map(int,re.search(r'def top \(h : ℕ\) : ℕ := topRead topLane \d+ h (\d+) (\d+)',nums).groups())
        found=[]
        for m in ENDPOINT.finditer(text):
            theorem = m[1]
            a,b,y,h,s,ta,sq,f,expected=map(int,m.groups()[1:])
            if ta!=a or y!=declared_y or not re.search(r'\brw \['+theorem+r'\]',text):
                raise ValueError(f'Unlinked endpoint {module.name} {theorem}')
            rough, top = values(lanes,z,a,y,split)
            result=dict(zip(FIELDS,(band,module.name,theorem,a,b,z,y,split,rough,top,h,s,sq,f,expected),strict=True))
            if margin(result)!=expected or expected<=0:
                raise ValueError(f'{module.name}/{theorem}: {margin(result)} != {expected} (rough {rough}, top {top})')
            found.append(result)
        if not found:
            raise ValueError(f'Missing endpoints in {module.name}')
        first=start
        for r in found:
            if r['first']!=first:
                raise ValueError(f'Gap in {module.name} before {r["first"]}')
            first=r['past']
        if first!=stop or not re.search(r'last\s*:\s*h\s*<\s*'+str(first)+r'\)',text):
            raise ValueError(f'Wrong end height in {module.name}')
        yield from found


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input',type=Path)
    parser.add_argument('--lanes',type=Path)
    parser.add_argument('--export',type=Path)
    args=parser.parse_args()
    if args.lanes:
        with open_lanes(args.lanes) as lanes:
            rows=list(extract(args.input,lanes))
    else:
        with args.input.open(newline='') as f:
            rows=list(csv.DictReader(f,delimiter='\t'))
    if not rows or any(int(r['margin'])<=0 or margin(r)!=int(r['margin']) for r in rows):
        raise ValueError('Invalid endpoint receipt')
    for band,(start,stop) in BANDS.items():
        frontier=start
        for row in sorted((r for r in rows if int(r['band'])==band),key=lambda r:int(r['first'])):
            if int(row['first'])!=frontier:
                raise ValueError(f'Gap or duplicate in band {band} at {frontier}')
            frontier=int(row['past'])
        if frontier!=stop:
            raise ValueError(f'Expected band {band} to end at {stop}, computed {frontier}')
    if args.export:
        with args.export.open('w',newline='') as f:
            w=csv.DictWriter(f,fieldnames=FIELDS,delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(rows)
    print(f'{len({r["band"] for r in rows})} active bands with {len(rows)} exact positive integer endpoint comparisons, minimum {min(int(r["margin"]) for r in rows)}')


if __name__=='__main__':main()
