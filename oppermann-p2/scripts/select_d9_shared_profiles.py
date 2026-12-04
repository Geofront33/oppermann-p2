#!/usr/bin/env python3
"""Select one archived profile per marker column and refund box for a band."""

import argparse
import csv
from itertools import product
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory


PROJECT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROJECT))

import check_d9_compact_cell as compact
from check_d9_compact_band import PanelReadout, marker_price
from check_dyadic_profile import square_debit
from check_second_d9_weighted_cells import rectangle


def marker_plan(archive):
    records, block = {}, []
    for line in (archive / 'markers.tsv').read_text().splitlines():
        block.append(line)
        tag, index, *_ = line.split()
        if tag == 'column':
            records[int(index)] = tuple(block)
            block.clear()
    if block:
        raise ValueError(f'unclosed marker column in {archive}')
    return records


def pair_plan(archive):
    with (archive / 'pairs.tsv').open() as source:
        reader = csv.DictReader(source, delimiter='\t')
        rows = {(int(row['p']), int(row['q'])): row for row in reader}
        return reader.fieldnames, rows


def endpoint_prices(height, cutoff, trim, marker_end, archives, endpoints, rectangle_bound):
    compact.geometry.Z = cutoff
    with TemporaryDirectory(prefix='oppermann-d9-profiles-') as temporary:
        work = Path(temporary)
        engine, pair_models, program, weighted = compact.setup(work)
        orders = PROJECT / 'data/d9-variable-marker-orders.tsv'
        markers = compact.profiles(engine, cutoff, orders, cutoff, 1, 1)
        panels = {a%2: (a, *compact.physical_rows(work, program, a, cutoff, width_cap=2*compact.MASTER+49))
                  for a in endpoints[2:]}
        for a in endpoints:
            y, j = trim+(a-height)//2, a+1
            anchor, width, panel = panels[a%2]
            words = PanelReadout(width, panel, 2*(anchor-a))
            compact.fine.WIDTH = words.width
            gross = compact.cell_summary(a,j,y,cutoff,words,[],[])['gross']
            mark_costs, pair_credits = [], []
            for archive in archives:
                price, _ = marker_price(height, True, rectangle_bound)
                _, marks = compact.markers(markers,words,weighted,a,y,cutoff,archive,price,analytic_end=marker_end)
                _, pairs = compact.pairs(pair_models,words,a,j,y,cutoff,archive,last_bit=66)
                if not mark_costs:
                    physical_marked = sum(cost for _,cost,analytic in marks if not analytic)
                    physical_credit = {(p,q): physical for p,q,_,physical,_ in pairs}
                mark_costs.append({i: cost for i,cost,analytic in marks if analytic})
                pair_credits.append({(p,q): credit for p,q,credit,_,_ in pairs})
            yield gross-square_debit(a,cutoff)-physical_marked, mark_costs, pair_credits, physical_credit


def select(output, height, span, cutoff, trim, marker_end, archives, weights, *, rectangle_bound=rectangle):
    endpoints = [height, height+1, height+2*((span-1)//2), height+1+2*((span-2)//2)]
    mark_plans = [marker_plan(archive) for archive in archives]
    pair_plans = [pair_plan(archive) for archive in archives]
    prices = list(endpoint_prices(height, cutoff, trim, marker_end, archives, endpoints, rectangle_bound))
    pair_keys = set.union(*(set(rows) for _,rows in pair_plans))
    marks = {i: [(k,tuple(row[1][k][i] for row in prices)) for k in range(len(archives))]
             for i in range(cutoff//4,marker_end+1)}
    pairs = {key: [(k,tuple(row[2][k].get(key,row[3].get(key,0)) for row in prices))
                   for k,(_,rows) in enumerate(pair_plans) if key in rows]
             for key in sorted(pair_keys)}
    baseline = [row[0]+sum(value for key,value in row[3].items() if key not in pair_keys)
                for row in prices]

    def choose(trial):
        def amount(candidate):
            return sum(w*v for w,v in zip(trial,candidate[1],strict=True))
        marker_choice = {key:min(options,key=amount)[0] for key,options in marks.items()}
        pair_choice = {key:max(options,key=amount)[0] for key,options in pairs.items()}
        margins = []
        for endpoint,(_,marked,credits,physical) in zip(baseline,prices,strict=True):
            debit = sum(marked[k][i] for i,k in marker_choice.items())
            credit = sum(credits[k].get(key,physical.get(key,0)) for key,k in pair_choice.items())
            margins.append(endpoint-debit+credit)
        return margins,marker_choice,pair_choice

    if weights is None:
        trials = (candidate for candidate in product((0,1,2,4,8),repeat=4) if any(candidate))
        weights, selected = max(((trial,choose(trial)) for trial in trials),
                                key=lambda result: (min(result[1][0]),sum(result[1][0])))
    else:
        selected = choose(weights)
    endpoint_margins,marker_choice,pair_choice = selected

    output.mkdir(parents=True, exist_ok=True)
    with (output/'markers.tsv').open('w') as output_file:
        for i,k in marker_choice.items():
            print('\n'.join(mark_plans[k][i]),file=output_file)
    with (output/'pairs.tsv').open('w') as output_file:
        writer = csv.DictWriter(output_file,fieldnames=pair_plans[0][0],delimiter='\t',lineterminator='\n')
        writer.writeheader()
        for key,k in pair_choice.items():
            writer.writerow(pair_plans[k][1][key])
    result = dict(span=span, weights=weights, endpoint_heights=endpoints, endpoint_margins=endpoint_margins,
                  marker_sources=[sum(n==k for n in marker_choice.values()) for k in range(len(archives))],
                  pair_sources=[sum(n==k for n in pair_choice.values()) for k in range(len(archives))])
    (output/'proposal.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--height', type=int, required=True)
    parser.add_argument('--span', type=int, required=True)
    parser.add_argument('--cutoff', type=int, required=True)
    parser.add_argument('--trim', type=int, required=True)
    parser.add_argument('--analytic-mark-end', type=int, required=True)
    parser.add_argument('--plans', type=Path, nargs='+', required=True)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--endpoint-weights', nargs=4, type=int, default=[1,1,1,1])
    mode.add_argument('--balance-endpoints', action='store_true')
    args = parser.parse_args()
    if args.span < 4 or min(args.endpoint_weights) < 0 or not sum(args.endpoint_weights):
        parser.error('use at least two elevations per parity and nonnegative weights with positive sum')
    select(args.output, args.height, args.span, args.cutoff, args.trim, args.analytic_mark_end,
           args.plans, None if args.balance_endpoints else args.endpoint_weights)
