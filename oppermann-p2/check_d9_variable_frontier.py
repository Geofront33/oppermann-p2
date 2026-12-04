"""Replay the distinct-prime D9 ledger with the archived variable cutoffs."""

import argparse
import json
import os
from pathlib import Path
import runpy
import subprocess
from tempfile import TemporaryDirectory

import check_dyadic_fine as fine
from check_dyadic_band import ARCHIVE, build_programs
from check_dyadic_profile import square_debit
from check_d9_lower_sliced import PROJECT, WIDTH, TOP, Z, endpoint, price_parts, reciprocal_mass, write_table
from check_d9_repriced_columns import weighted_mass
from check_d9_upper_retimed import build_lanes
from check_second_d9_weighted_cells import Q, fraction, product, choices, rectangle


def compile_program(work, source, name):
    program = work / name
    subprocess.run([os.environ.get('CXX', 'c++'), '-O3', '-std=c++20',
                    '-fsanitize=signed-integer-overflow', '-fno-sanitize-recover=signed-integer-overflow',
                    '-I', source, PROJECT/f'{name}.cpp', '-o', program], check=True)
    return program


def marked_proposals(program, a, z, y, degrees):
    control = ' '.join(map(str, (a,z,y,22,16,*degrees)))+'\n'
    response = subprocess.check_output([program,'40','1000','--all-markers'], input=control, text=True)
    norm = fraction(309*z,500)
    best = {}
    cells = []
    for line in response.splitlines():
        tag, raw, *values = line.split()
        i = int(raw)
        if tag == 'cell':
            r, rho, method, lag = map(int, values)
            price = min((rectangle(i,r,rho,m,j,a) for m,j in choices(i,r,method,lag)),
                        key=lambda row:(row[-1],row[1],row[2]))
            cells.append((r,*price))
        elif tag == 'column':
            level, end, early, relative = map(int, values)
            if [r for r,*_ in cells] != list(range(early,end)):
                raise ValueError(f'incomplete marking level {level} for column {i}')
            lo, hi = max(z,4*i), min(y,4*(i+1))
            cap = fraction(y-lo,y)
            harmonic = product(weighted_mass(4*lo,4*hi,y,local_root=i<=62,schoenfeld_tail=i>=63), Q+relative)
            spatial = product(cap, early*product(norm,1)+sum(product(norm,c[-1]) for c in cells))
            price = harmonic+spatial
            previous = best.get(i)
            if previous is None or (price,level) < previous[0]:
                best[i] = ((price,level), tuple(cells), (level,end,early,harmonic,spatial))
            cells.clear()
        else:
            raise ValueError(f'wrong marked row type {tag}')
    if cells:
        raise ValueError('unclosed marked column')
    return best


def pair_proposals(program, a, z, y):
    raw = subprocess.check_output([program,'--reprice-variable'],input=f'{a} {z} {y}\n',text=True)
    height, cutoff, score, *boxes = raw.split()
    if (int(height),int(cutoff),int(score)) != (a,z,y):
        raise ValueError('incorrect pair row')
    result = {}
    for item in boxes:
        parsed = item.split(':')
        p,q,_,_,_,_,level,mode,error,word = map(int,parsed[:10])
        if len(parsed) != 25 or any(int(kind) not in (0,3) for kind,_ in (v.split(',') for v in parsed[10:])):
            raise ValueError(f'unsupported pair profile for {(p,q)}')
        if not (z//4 <= p < q and p <= 69 and (p,q) not in result and y+4*(p+q+2) <= a+1):
            raise ValueError(f'incorrect pair box {(p,q)}')
        result[p,q] = (p,q,level,mode,error,word,*parsed[10:])
    return result


def physical_proposals(words, a, z, y, upper):
    old_width, old_top, old_mass = fine.WIDTH, fine.TOP, fine.fine_lower_mass
    try:
        fine.WIDTH, fine.TOP = WIDTH, TOP
        fine.fine_lower_mass = lambda s: reciprocal_mass(s-1,16)
        return fine.fine_physical_refunds(words,Z,-2*(a-1956),upper,z,y)
    finally:
        fine.WIDTH, fine.TOP, fine.fine_lower_mass = old_width, old_top, old_mass


def marker_ledger(lane_words, lane, a, z, y, weighted, markers):
    proof_rows, prices = [], []
    for i in range(z//4,(y-1)//4+1):
        lo,hi = max(z,4*i),min(y,4*(i+1))
        direct = fine.fine_mark_bound(lane_words,lane,lo,hi,y,weighted)
        if i not in markers or direct <= markers[i][0][0]:
            prices.append((i,direct,0))
            continue
        (bill,_), rectangular, info = markers[i]
        proof_rows.extend(('cell',i,*record) for record in rectangular)
        proof_rows.append(('column',i,*info))
        prices.append((i,bill,1))
    return proof_rows, prices


def pair_ledger(lane_words, a, z, y, j, boxes):
    physical = physical_proposals(lane_words,a,z,y,j)
    credits, data = [], []
    for p,q in sorted(set(boxes)|set(physical)):
        direct = physical.get((p,q),0)
        proposal = boxes.get((p,q))
        analytic = 0
        if proposal is not None:
            _,base,left,right = price_parts(p,q,proposal[4],proposal[5],1,y,j,z)
            analytic = base+sum(left)+sum(right)
        credits.append((p,q,max(direct,analytic),direct,analytic))
        if direct < analytic:
            data.append(proposal)
    return credits, data


def height_ledger(lane_words, a, z, y, j, boxes, prices):
    k = a-1956
    if not (Z <= z <= 215 and 4*y < 2*k+WIDTH and 2*y <= j < 3*y and j <= z+2*y):
        raise ValueError(f'inadmissible profile parameters at {a}, upper height {j}')
    index = 2*(z-Z)*WIDTH
    gross = (Q-lane_words[index+WIDTH])*(Q*(3*y-j)//y)//Q
    credits, data = pair_ledger(lane_words,a,z,y,j,boxes)
    marked, refund, debit = sum(r[1] for r in prices),sum(r[2] for r in credits),square_debit(a,z)
    summary = dict(a=a,Z=z,Y=y,J=j,k=k,lower=endpoint(a),upper=endpoint(j)-1,
                   gross=gross,marked=marked,refund=refund,debit=debit,
                   margin=gross-marked+refund-debit,analytic_markers=sum(r[2] for r in prices),
                   analytic_pairs=len(data),pairs=len(credits))
    return summary, credits, data


def write_ledger(cell, proof_rows, prices, result):
    summary, credits, data = result
    cell.mkdir(exist_ok=True)
    with (cell/'markers.tsv').open('w') as out:
        for row in proof_rows:
            print(*row,sep='\t',file=out)
    write_table(cell/'marked-costs.tsv',('i','bill','analytic'),prices)
    write_table(cell/'pair-costs.tsv',('p','q','bill','physical','analytic'),credits)
    write_table(cell/'pairs.tsv',('p','q','level','penalty','error','spatial',
                *(f'profile_{i}' for i in range(1,16))),data)
    (cell/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')


def replay(output, heights, span=1, until=None, levels=None):
    output.mkdir(parents=True,exist_ok=True)
    if levels is None:
        levels = PROJECT/'data'/'dyadic-profile-levels.txt'
    rows = {int(fields[0]): tuple(map(int,fields))
            for line in levels.read_text().splitlines()
            if (fields:=line.split())}
    with TemporaryDirectory(prefix='oppermann-d9-variable-frontier-') as directory:
        work = Path(directory)
        source = build_programs(work,ARCHIVE,('wheel_corners','cofactors'))
        marker_program = compile_program(work,source,'d9_reprice_columns')
        pair_program = compile_program(work,source,'dyadic_profile_pairs')
        _, lane_words = build_lanes(work,source)
        weighted = runpy.run_path(str(source/'terminal.py'))['weighted']

        def ledger(a):
            if a not in rows:
                raise ValueError(f'no marker-level layout at height {a} in {levels}')
            _,z,y,penalty,focus,*degrees = rows[a]
            if (penalty,focus) != (22,16) or len(degrees) != (y-1)//4+1-z//4:
                raise ValueError(f'invalid archived cutoff or marker dimensions at {a}')
            markers = marked_proposals(marker_program,a,z,y,[min(1000,d) for d in degrees])
            boxes = pair_proposals(pair_program,a,z,y)
            lane = 2*(z-Z)*WIDTH-2*(a-1956)
            proof_rows, prices = marker_ledger(lane_words,lane,a,z,y,weighted,markers)
            result = height_ledger(lane_words,a,z,y,a+span,boxes,prices)
            if until is not None and result[0]['margin'] > 0:
                for upper in range(a+span+1,min(until,z+2*y,3*y-1)+1):
                    widened = height_ledger(lane_words,a,z,y,upper,boxes,prices)
                    if widened[0]['margin'] <= 0:
                        break
                    result = widened
            write_ledger(output/str(a),proof_rows,prices,result)
            summary = result[0]
            if until is None:
                print(a,z,y,summary['margin'],flush=True)
            else:
                print(a,summary['J'],z,y,summary['margin'],flush=True)
            return summary

        if until is None:
            for a in heights:
                ledger(a)
        else:
            a, = heights
            while a < until:
                summary = ledger(a)
                if summary['margin'] <= 0:
                    raise ValueError(f'nonpositive D9 margin at height {a}')
                a = summary['J']


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    parser.add_argument('--height',type=int,nargs='+',default=[1983])
    parser.add_argument('--levels',type=Path,help='Use the chosen heights from this marker-level layout.')
    parser.add_argument('--span',type=int,default=1)
    parser.add_argument('--until',type=int,help='Greedily continue to this exclusive upper height')
    args = parser.parse_args()
    if args.span < 1:
        parser.error('span must be positive')
    if args.until is not None and (len(args.height) != 1 or args.span != 1 or
                                   not args.height[0] < args.until <= 2210):
        parser.error('--until needs one starting height below the endpoint, at most 2210')
    replay(args.output,args.height,args.span,args.until,args.levels)
