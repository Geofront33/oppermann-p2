#!/usr/bin/env python3
"""Search shared compact D9 marker levels and price them at four endpoints."""

import argparse
from functools import cache, partial
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

PROJECT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROJECT))

import check_d9_compact_cell as compact
from check_d9_compact_band import replay
from check_second_d9_weighted_cells import Q, fraction, power, product, rectangle
from scripts.scout_d9_shared_lag_factors import lag_words
from scripts.select_d9_shared_profiles import marker_plan


def price(i, r, rho, method, lag, height, power_word=power, *, separate_modes=False):
    return rectangle(i, r, rho, method, lag, height, power_word, d7_density=lag_words,
                     separate_d7_modes=separate_modes)


def score_endpoints(first, span):
    return first, first+1, first+2*((span-1)//2), first+1+2*((span-2)//2)


def candidate_prices(model, plans, first, span, cutoff, trim, radius, rectangle_price=price):
    scores = score_endpoints(first, span)
    trims = tuple(trim+(score-first)//2 for score in scores)
    norm = fraction(309*cutoff, 500)
    dense_cap = fraction(623, 1000)

    @cache
    def quote(i, r, density, routes):
        low = min((rectangle_price(i, r, density, m, j, first) for m, j in routes),
                  key=lambda row: (row[-1], row[1], row[2]))
        method, lag = low[1:3]
        costs = tuple(product(norm, rectangle_price(i, r, density, method, lag, score)[-1])
                      for score in scores)
        return low, costs

    for i, columns in plans.items():
        profiles = [tuple(tuple(map(int, line.split()[2:])) for line in column) for column in columns]
        catalogue = {}
        for profile in profiles:
            for r, _, mode, lag, *rest in profile[:-1]:
                catalogue.setdefault(r, set()).update(compact.choices(i, r, mode, lag))
        seeds = {column[-1][0] for column in profiles}
        early = min(column[-1][2] for column in profiles)
        levels = sorted({j for level in seeds for j in range(level-radius, level+radius+1, 4)
                         if 8 <= j < 1001})
        cap = tuple(fraction(y-max(cutoff,4*i), y) for y in trims)
        mass = tuple(compact.mark_mass(max(cutoff,4*i), min(y,4*(i+1)), y) for y in trims)
        options = []
        for level in levels:
            end = (level+3)//4
            starts = min(early, end)
            error, *support = model[cutoff, level]
            sums = [starts*product(norm, 1)]*len(scores)
            rows = []
            for r in range(starts, end):
                density = Q if r < 15 else dense_cap
                slack = end-r
                if slack <= len(support):
                    density = min(density, support[slack-1])
                routes = set(compact.choices(i, r, 0, 0))
                routes.update(catalogue.get(r, ()))
                for neighbor in (r-1, r+1):
                    routes.update((m,j) for m,j in catalogue.get(neighbor, ())
                                  if (m == 3 and j <= r) or m == 4)
                row, bill = quote(i, r, density, tuple(sorted(routes)))
                rows.append(('cell', i, r, *row))
                sums = [old+extra for old,extra in zip(sums,bill,strict=True)]
            harmonic = tuple(product(w,Q+error) for w in mass)
            spatial = tuple(product(w,v) for w,v in zip(cap,sums,strict=True))
            bill = tuple(w+v for w,v in zip(harmonic,spatial,strict=True))
            rows.append(('column', i, level, end, starts, harmonic[0], spatial[0]))
            options.append((bill,rows))
        yield i, options


def search(output, first, span, cutoff, trim, end, radius, archives, pair_source, weights,
           *, plan_only=False, separate_modes=False):
    plans = [marker_plan(archive) for archive in archives]
    columns = {i: [plan[i] for plan in plans if i in plan] for i in range(cutoff//4,end+1)}
    if any(not choices for choices in columns.values()):
        raise ValueError('missing starting level for an analytic marker column')
    with TemporaryDirectory(prefix='oppermann-compact-marker-levels-') as temp:
        work = Path(temp)
        engine, _, _, _ = compact.setup(work)
        model = compact.profiles(engine, cutoff, PROJECT/'data'/'d9-variable-marker-orders.tsv',
                                 cutoff, 1, 1)
        rectangle_price = partial(price, separate_modes=separate_modes)
        options = tuple(candidate_prices(model, columns, first, span, cutoff, trim, radius, rectangle_price))
    output.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(pair_source/'pairs.tsv', output/'pairs.tsv')
    result = []
    with (output/'markers.tsv').open('w') as file:
        for i, candidates in options:
            values, rows = min(candidates,key=lambda item: sum(w*v for w,v in zip(weights,item[0],strict=True)))
            for row in rows:
                print(*row, sep='\t', file=file)
            result.append(dict(column=i, level=rows[-1][2], endpoint_costs=values))
    totals = [sum(row['endpoint_costs'][k] for row in result) for k,_ in enumerate(weights)]
    (output/'retuned-markers.json').write_text(json.dumps(dict(weights=weights, totals=totals, columns=result),
                                                         indent=2)+'\n')
    print(first, trim, 'new marker costs', totals, flush=True)
    if not plan_only:
        replay(output/'replay', first, span, cutoff, trim, output, True,
               analytic_end=end, rectangle_bound=rectangle_price)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--start', type=int, required=True)
    parser.add_argument('--span', type=int, default=4)
    parser.add_argument('--cutoff', type=int, required=True)
    parser.add_argument('--trim', type=int, required=True)
    parser.add_argument('--analytic-mark-end', type=int, required=True)
    parser.add_argument('--radius', type=int, default=24)
    parser.add_argument('--archives', nargs='+', type=Path, required=True)
    parser.add_argument('--pair-source', type=Path, required=True)
    parser.add_argument('--weights', nargs=4, type=int, default=(2,1,2,2))
    parser.add_argument('--plan-only', action='store_true', help='write the shared plan without generating its readouts')
    parser.add_argument('--separate-d7-modes', action='store_true', help='select levels using both D7 Fourier norms')
    args = parser.parse_args()
    if args.span < 4 or args.radius < 0 or args.radius%4 or min(args.weights) < 0 or not sum(args.weights):
        parser.error('use a span of at least four, a nonnegative radius divisible by four and positive total weight')
    search(args.output,args.start,args.span,args.cutoff,args.trim,args.analytic_mark_end,args.radius,
           args.archives,args.pair_source,args.weights, plan_only=args.plan_only,
           separate_modes=args.separate_d7_modes)


if __name__ == '__main__':
    main()
