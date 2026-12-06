#!/usr/bin/env python3
"""Replay the source-linked shared mark/refund comparisons for D9 bands 30 and 31."""
import argparse
import csv
from fractions import Fraction
from pathlib import Path
import re

FAMILIES = (
    (30,2260,2293,((2260,2276,'AdaptiveD9CompactBand'),(2276,2293,'AdaptiveD9CompactBand'))),
    (31,2293,2325,((2293,2309,'AdaptiveD9SeparatedMark'),(2309,2325,'AdaptiveD9SeparatedMark'))),
    (31,2325,2354,((2325,2335,'AdaptiveD9SharedMark'),(2335,2347,'AdaptiveD9SharedMark'),(2347,2354,'AdaptiveD9SharedMark'))),
)
FIELDS = 'band module score trim physical_gross physical_mark physical_refund analytic_mark analytic_refund square mark_slack refund_slack target_floor margin_floor'.split()


def src(root,name):
    return (root/(name+'.lean')).read_text()


def extract_nums(pat,text):
    match=re.search(pat,text)
    if match is None:
        raise ValueError(f'Missing source pattern: {pat}')
    return tuple(map(int,match.groups()))


def parity(name,text):
    return extract_nums(r'\b'+name+r'[^\n]*if [pk]\.val(?:%2)?=0 then (\d+) else (\d+)',text)


def trim(text):
    return extract_nums(r'def trim \(k : Fin \d+\) : ℕ := (\d+)\+k.val/2',text)[0]


def lerp(left,right,j,last):
    return Fraction(left*(last-j)+right*j,last)


def floor_expr(row):
    t=lambda key:Fraction(row[key])
    return (t('physical_gross')-t('physical_mark')+t('physical_refund')-t('analytic_mark')+t('analytic_refund'))/t('trim')-t('square')


def build(root):
    for band,gstart,gstop,segments in FAMILIES:
        global_dir=root/f'AdaptiveD9CompactBand{gstart}Through{gstop}'
        gy=trim(src(global_dir,'Prices'))
        a,b,c,d,e,f=extract_nums(r'then ⟨(\d+),(\d+),(\d+)⟩ else ⟨(\d+),(\d+),(\d+)⟩',src(global_dir,'AffineRefund'))
        receipts=((a,b,c),(d,e,f))
        refund=src(global_dir,'RefundChord')
        ref_left,ref_right=parity('firstRefund',refund),parity('lastRefund',refund)
        ref_slack=extract_nums(r'commonRefundChord k ≤ \(trim k:ℝ\)\*partitionedAnalyticCredit k\+\(trim k:ℝ\)\*(\d+)',src(global_dir,'RefundEndpoints' if band==30 else 'RefundVerified'))[0]
        for a,b,prefix in segments:
            local=root/f'{prefix}{a}Through{b}'
            y0=trim(src(local,'Prices'))
            n=b-a
            gross=src(local,'PhysicalGross')
            gross_edge=list(map(int,re.search(r'def endpointGrossReceipts : Array ℕ := #\[([0-9,]+)\]',gross)[1].split(',')))
            assert len(gross_edge)==n
            rough_start,rough_step=parity('first :=',gross),parity('step :=',gross)
            edge_l,edge_r=extract_nums(r'if k.val<(\d+) ∨ (\d+)≤k.val then',gross)
            paid=src(local,'PaidReceipts')
            mark_first,mark_last=parity('firstMarkPrice',paid),parity('lastMarkPrice',paid)
            mark_env=re.findall(r'let r := \(\(\(trim k\):ℝ\)-(\d+)\)/(\d+)\s*\(1-r\)\*(\d+)\+r\*(\d+)\+(\d+)\*\(trim k-(\d+):ℕ\)',src(local,'PhysicalTail'))
            assert len(mark_env)==2
            marker=src(local,'MarkerChord')
            mark_left,mark_right=parity('firstMarked',marker),parity('lastMarked',marker)
            mark_slack=extract_nums(r'analyticMarkedFor packedPower k ≤ localMarkChord k\+\(trim k:ℝ\)\*(\d+)',marker)[0]
            check=src(local,'SharedFinish' if band==30 else 'Verified')
            target=extract_nums(r'\((\d+):ℝ\)\*trim k ≤ physicalGrossLower k',check)[0]
            square=extract_nums(r'dyadicSquareDebit \(localHeight k\) \d+ scale=(\d+)',check)[0]
            for k in range(n):
                score=a+k
                p,j=k%2,k//2
                y=y0+j
                last=(n-1-p)//2
                gp,gj=(score-gstart)%2,(score-gstart)//2
                glast=(gstop-gstart-1-gp)//2
                assert y==gy+gj
                g=y*gross_edge[k] if k<edge_l or k>=edge_r else (rough_start[p]+j*rough_step[p])*(3*y-score-1)-2*y
                if j==0:
                    m=y*mark_first[p]
                elif j==last:
                    m=y*mark_last[p]
                else:
                    base,width,v0,v1,steps,base2=map(int,mark_env[score%2]);assert base==base2
                    m=lerp(v0,v1,y-base,width)+steps*(y-base)
                initial,boxes,slope=receipts[gp]
                pr=gy*initial if gj==0 else gy*initial+gj*slope-256*boxes*y
                am=lerp(y0*mark_left[p],(y0+last)*mark_right[p],j,last)
                ar=lerp(ref_left[gp],ref_right[gp],gj,glast)
                row=dict(zip(FIELDS[:-1],(band,local.name,score,y,g,m,pr,am,ar,square,mark_slack,ref_slack,target),strict=True))
                row['margin_floor']=(floor_expr(row)-mark_slack-ref_slack)//1
                yield row


def check(rows):
    for row in rows:
        m=floor_expr(row)
        floor=m-int(row['mark_slack'])-int(row['refund_slack'])
        if m<int(row['target_floor']) or floor//1!=int(row['margin_floor']) or floor<=0:
            raise ValueError(f'Failed exact floor at {row["score"]}: raw={m}, floor={floor}, expected raw >= {row["target_floor"]}')
    for band,lo,hi in ((30,2260,2293),(31,2293,2354)):
        rr=[r for r in rows if int(r['band'])==band]
        if sorted(int(r['score']) for r in rr)!=list(range(lo,hi)):
            raise ValueError(f'Incomplete score list for band {band}')
        print(f'Band {band}: {len(rr)} exact scores, minimum integer margin {min(int(r["margin_floor"]) for r in rr)}')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input',type=Path)
    parser.add_argument('--export',type=Path)
    args=parser.parse_args()
    if args.input.is_dir():
        rows=list(build(args.input))
    else:
        with args.input.open(newline='') as f:
            rows=list(csv.DictReader(f,delimiter='\t'))
    check(rows)
    if args.export:
        with args.export.open('w',newline='') as f:
            w=csv.DictWriter(f,fieldnames=FIELDS,delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(rows)


if __name__=='__main__':main()
