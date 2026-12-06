#!/usr/bin/env python3
"""Replay active literal quarter-score and height envelope comparisons."""
import argparse
from collections import defaultdict
import csv
from fractions import Fraction
from pathlib import Path
import re

FIELDS = 'band source panel side formula reserve B Y anchor harmonic late square refund slow fast rounding displacement floor'.split()
STMT = re.compile(r'(?:private )?theorem margin(\d+)(?:_(left|right))?\s*:\s*(\d+)\s*<\s*(quarterEnvelopeMargin|dualEnvelopeMargin|envelopeMargin)\s+((?:\d+\s+){9,10})\((\d+):ℕ\)\s*:= by')
EXPECTED_SCORES = dict(zip(range(33,54),zip(
    (2360,2371,2418,2422,2428,2432,2440,2448,2458,2468,2480,2483,2491,2501,2515,2531,2540,2546,2555,2565,2577),
    (2371,2418,2422,2428,2432,2440,2448,2458,2468,2480,2483,2491,2501,2515,2531,2540,2546,2555,2565,2577,2584),
),strict=True))
EXPECTED_SCORES.update(dict(zip(range(81,87),zip(
    (2952,2976,3008,3044,3080,3116),(2976,3008,3044,3080,3116,3156),
),strict=True)))
PANEL = re.compile(r'verified_panel \(first:=(\d+)\) \(past:=(\d+)\) \(B:=(\d+)\) \(T:=(\d+)\) \(F:=(\d+)\)')


def evaluate(r):
    q={k:int(r[k]) for k in FIELDS[5:-1]}
    f=r['formula']
    stride = 1 if f=='quarterEnvelopeMargin' else 4
    slow,fast=(Fraction(9371,10000),Fraction(8974,10000)) if stride==1 else (Fraction(193,250),Fraction(13,20))
    correction=4 if f=='envelopeMargin' else 2
    return (Fraction(q['B']*(3*q['Y']-stride*(q['anchor']+1+q['displacement'])),q['Y'])
            -q['harmonic']-q['late']-q['square']+q['refund']-q['rounding']-correction
            -q['slow']*slow**q['displacement']-q['fast']*fast**q['displacement'])


def score(r):
    stride=1 if r['formula']=='quarterEnvelopeMargin' else 4
    return stride*(int(r['anchor'])+int(r['displacement']))


def endpoint_rows(path, band):
    text=path.read_text()
    values={}
    for m in STMT.finditer(text):
        panel,side,reserve,formula,nums,d=m.groups()
        side = side or "left"
        args=list(map(int,nums.split()))
        if formula=='envelopeMargin':args.insert(8,0)
        raw=dict(zip(FIELDS[:-1],(band,path.name,panel,side,formula,int(reserve),*args,int(d)),strict=True))
        v=evaluate(raw)
        if v<=raw['reserve'] or raw['reserve']<=0:
            raise ValueError(f'Endpoint margin failed in {path.name} at {panel} {side}')
        raw['floor']=v//1
        values[(int(panel),side)]=raw
    partitions=[]; used=[]
    for u,v,b,t,f in PANEL.findall(text):
        u,v,b,t,f=map(int,(u,v,b,t,f))
        L=values.get((u,'left'))
        R=values.get((u,'right'),L if v==u+1 else None)
        if L is None or R is None:
            continue
        stride=1 if L['formula']=='quarterEnvelopeMargin' else 4
        if score(L)!=stride*u or score(R)!=stride*(v-1) or any((r['B'],r['late'],r['refund'])!=(b,t,f) for r in (L,R)):
            raise ValueError(f'Endpoint declarations disagree with their panel in {path.name}: {u}')
        partitions.append((stride*u,stride*v)); used.extend([L,R])
    return partitions,used


def imports(path, prefix):
    return re.findall(r'^import OppermannP2\.Analytic\.('+prefix+r'\w+)\s*$',path.read_text(),re.M)


def read_bands(path):
    with path.open(newline='') as f:yield from csv.DictReader(f,delimiter='\t')


def source_cases(lean, band):
    i=int(band['index']); d=band['declaration']
    if i in (33,34):
        wrapper=lean/('D9WeightedBand590Through59275.lean' if i==33 else 'D9WeightedBand59275Through6045.lean')
        return [lean/(m+'.lean') for m in imports(wrapper,'D9WeightedBand')]
    if 35<=i<=53:
        return [lean/('D9WeightedBand'+d.split('.')[-2].removeprefix('H')+'.lean')]
    if not 81<=i<=125:return []
    text=lean/'HeadTail'/'HeadTailFiniteBridgeAudit.lean'
    active=set(imports(text,'D9'))
    h=d.split('.')[1].removeprefix('H')
    candidates=[lean/(f'D9CoarseVerified{h}.lean'),lean/(f'D9CoarseScaled{h}.lean')]
    return [p for p in candidates if p.stem in active and p.is_file()]


def extract(bands, lean):
    all_rows=[]; completed=[]; partial=[]
    for band in bands:
        i=int(band['index'])
        if not (33<=i<=53 or 81<=i<=125):continue
        endpoints=[]; rows=[]
        for path in source_cases(lean,band):
            verified,data=endpoint_rows(path,i); endpoints+=verified;rows+=data
        lo,hi=map(int,(band['score_start'],band['score_stop']))
        frontier=lo
        for a,b in sorted(endpoints):
            if a<=frontier:frontier=max(frontier,b)
        if frontier>=hi:
            all_rows.extend(rows);completed.append(i)
        elif rows:partial.append((i,frontier,hi))
    print('Closed bands',completed)
    print('Partially matched bands',partial)
    return all_rows


def check(rows):
    covered=defaultdict(lambda: defaultdict(list))
    for r in rows:
        v=evaluate(r)
        if v<=int(r['reserve']) or v//1!=int(r['floor']) or int(r['reserve'])<=0:
            raise ValueError(f'Invalid envelope receipt: {r}')
        covered[int(r['band'])][(r['source'],r['panel'])].append(r)
    if covered.keys()!=EXPECTED_SCORES.keys():
        raise ValueError('Incomplete band list')
    for band, panels in covered.items():
        intervals=[]
        for endpoints in panels.values():
            if len(endpoints)!=2:
                raise ValueError(f'Expected two endpoints: {endpoints}')
            left,right=endpoints
            formula=left['formula']
            if any(left[k]!=right[k] for k in FIELDS[4:-2]):
                raise ValueError(f'Mismatched endpoint parameters: {endpoints}')
            stride=1 if formula=='quarterEnvelopeMargin' else 4
            intervals.append((score(left),score(right)+stride))
        lo,hi=EXPECTED_SCORES[band]
        for a,b in sorted(intervals):
            if a>lo or b<a:
                raise ValueError(f'Gap in band {band} at {lo}')
            lo=max(lo,b)
        if lo!=hi:
            raise ValueError(f'Expected band {band} to end at {hi}, computed {lo}')
    print(f'{len(covered)} active bands, {sum(map(len,covered.values()))} panels, {len(rows)} positive endpoint comparisons')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input',type=Path);parser.add_argument('--lean',type=Path);parser.add_argument('--export',type=Path)
    args=parser.parse_args()
    rows=extract(list(read_bands(args.input)),args.lean) if args.lean else list(read_bands(args.input))
    check(rows)
    if args.export:
        with args.export.open('w',newline='') as f:
            w=csv.DictWriter(f,fieldnames=FIELDS,delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(rows)


if __name__=='__main__':main()
