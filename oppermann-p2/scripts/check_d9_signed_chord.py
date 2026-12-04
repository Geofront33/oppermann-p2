#!/usr/bin/env python3
"""Replay cleared signed analytic endpoints for a shared compact D9 band."""

import argparse
import csv
from fractions import Fraction
import json
from math import ceil
from pathlib import Path
import runpy
import sys


PROJECT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROJECT))

from check_d9_compact_band import parity_physical
from check_d9_compact_cell import analytic_refund_terms


ROUTE_MIRROR = PROJECT / 'data/compact-d9/bands/2000-2008/generate-pair-routes.py'


def read(path):
    with path.open() as source:
        return list(csv.DictReader(source, delimiter='\t'))


def check(source, terminal_exact, budget, rectangle_cap=33, gross_growth=False, *, pair_slice_weights=None,
          physical_diagonal_only=False, exact_physical_endpoints=False):
    route_price = runpy.run_path(str(ROUTE_MIRROR))['route_price']
    summary = json.loads((source / 'summary.json').read_text())
    cutoff, anchor = summary['cutoff'], summary['anchor']
    rows = summary['rows'][:-1]
    endpoints = [(phase, phase + 2*((len(rows)-1-phase)//2)) for phase in range(2)]
    if any(first == last for first, last in endpoints):
        raise ValueError('each parity needs two endpoint rows')

    profiles = read(source / 'pairs.tsv')
    physical_pairs = [{} for _ in rows]
    for row in read(source / 'pair-readouts.tsv'):
        if row['analytic'] == '0':
            index = int(row['k'])
            box = int(row['p']), int(row['q'])
            physical_pairs[index][box] = int(row['bill'])
    fixed_physical = [
        set(physical_pairs[phase]).intersection(*physical_pairs[phase::2])
        for phase in range(2)
    ]
    if physical_diagonal_only:
        fixed_physical = [{(p,q) for p,q in selected if p==q} for selected in fixed_physical]
    prices = {k: [0, 0] for pair in endpoints for k in pair}
    marker_parts = {k: {} for k in prices}
    pair_parts = {k: [] for k in prices}
    marker_columns = [set() for _ in rows]
    physical_marks = [0 for _ in rows]
    for row in read(source / 'mark-readouts.tsv'):
        k, i, bill = (int(row[key]) for key in ('k', 'i', 'bill'))
        if row['analytic'] == '1':
            marker_columns[k].add(i)
            if k in prices:
                prices[k][0] += bill
                marker_parts[k][i] = bill
        else:
            physical_marks[k] += bill
    if not all(columns == marker_columns[0] for columns in marker_columns):
        raise ValueError('analytic marker columns must be fixed across the band')

    marker_count = len(marker_columns[0])
    rectangle_count = 0
    direct_exponents = []
    with (source / 'markers.tsv').open() as records:
        for line in records:
            tag, *fields = line.split()
            if tag == 'cell':
                i, r, density, method = map(int, fields[:4])
                rectangle_count += 1
                if method == 0 and density:
                    direct_exponents.extend([8*(i+r)-anchor, 8*(i+r)-rows[-1]['a']])

    gaps = []
    exponents = []
    selected_slices = [0, 0]
    route_words = []
    for row in profiles:
        p, q, level, error = (int(row[key]) for key in ('p', 'q', 'level', 'error'))
        if not 48 <= p < q:
            raise ValueError(f'invalid analytic pair {(p, q)}')
        support = [int(row[f'profile_{i}'].split(',')[1]) for i in range(1, 16)]
        code, _, _ = route_price(anchor, p, q, level, support, cutoff)
        packed = code
        for phase, (first, last) in enumerate(endpoints):
            if (p, q) in fixed_physical[phase]:
                pair_parts[first].append(0)
                pair_parts[last].append(0)
                continue
            signed = []
            for k in (first, last):
                row = rows[k]
                _, spatial, exponent = route_price(row['a'], p, q, level, support, cutoff, code)
                terms = list(analytic_refund_terms(p, q, error, row['J'], row['Y'], cutoff))
                gaps.append(terms[0][1])
                exponents.append(exponent)
                signed.append((spatial, terms))
            signed_prices = [
                [(mass-spatial)*weight//(denominator*rows[k]['Y']) for mass, weight, denominator in terms]
                for k, (spatial, terms) in zip((first, last), signed, strict=True)
            ]
            if pair_slice_weights is None:
                mask = [i for i, (mass, _, _) in enumerate(signed[1][1]) if mass > signed[1][0]]
            else:
                first_weight, last_weight = pair_slice_weights[2*phase:2*(phase+1)]
                mask = [i for i, (left, right) in enumerate(zip(*signed_prices, strict=True))
                        if first_weight*left + last_weight*right > 0]
            selected_slices[phase] += len(mask)
            packed |= sum(1 << i for i in mask) << (46 + 31*phase)
            for k, endpoint_prices in zip((first, last), signed_prices, strict=True):
                credit = sum(endpoint_prices[i] for i in mask)
                prices[k][1] += credit
                pair_parts[k].append(credit)
        route_words.append(packed)

    min_gap, max_gap = min(gaps), max(gaps)
    if min_gap < 16:
        raise ValueError('selected pair gaps are too small for the shared convex bound')
    if direct_exponents and max(direct_exponents) > -8:
        raise ValueError('direct marker exponent is outside the endpoint range')
    # The column allowance includes the harmonic, weight and unstored-cell rounding.
    # The pair bound adds one word per selected slice after pricing the space errors.
    marker_allowance = rectangle_cap*ceil(Fraction(309*cutoff,500))*rectangle_count + 4356*marker_count
    spatial_allowance = 105*ceil(Fraction(62*cutoff,100))+1
    pair_allowance = ceil(len(profiles)*(spatial_allowance*Fraction(4*max_gap+30,4*rows[0]['Y'])+31))
    if marker_allowance+pair_allowance > budget:
        raise ValueError('the requested budget is smaller than the shared rounding allowance')

    costs = {k: rows[k]['Y']*(mark-paid) for k, (mark, paid) in prices.items()}
    components = {k: {"trim": rows[k]['Y'], "marks": [part for _,part in sorted(marker_parts[k].items())],
                      "pairs": pair_parts[k], "cost": costs[k]} for k in prices}
    physical = {row['a']: row for row in parity_physical(source, terminal_exact, frozen_refund=True,
                                                       gross_growth=gross_growth,
                                                       physical_diagonal_only=physical_diagonal_only)}
    results = []
    for k, row in enumerate(rows):
        first, last = endpoints[k%2]
        span = last-first
        signed_chord = (last-k)*costs[first]+(k-first)*costs[last]
        if exact_physical_endpoints and k in prices:
            credit = sum(physical_pairs[k][box] for box in fixed_physical[k%2])
            physical_lower = row['Y']*(row['gross']-physical_marks[k]+credit-row['debit'])
        else:
            physical_lower = physical[row['a']]['physical_lower']
        margin = (span*physical_lower-signed_chord)//(span*row['Y'])
        results.append(dict(a=row['a'], Y=row['Y'], J=row['J'], physical_lower=physical_lower,
                            margin_before_slack=margin, margin_after_slack=margin-budget))
    result = dict(cutoff=cutoff, anchor=anchor, upper=summary['upper'], trim=summary['trim'],
                marker_columns=marker_count, marker_rectangles=rectangle_count, pair_profiles=len(profiles),
                direct_exponents=[min(direct_exponents), max(direct_exponents)] if direct_exponents else [],
                min_pair_gap=min_gap, max_pair_gap=max_gap, max_pair_exponent_over_128=max(exponents),
                selected_slices=selected_slices, terminal_exact=terminal_exact, slack=budget,
                marker_allowance=marker_allowance, pair_allowance=pair_allowance,
                endpoint_costs={rows[k]['a']: dict(mark=prices[k][0], signed_refund=prices[k][1], cost=costs[k])
                                for k in costs},
                min_after=min(row['margin_after_slack'] for row in results), rows=results)
    if gross_growth:
        result['rough_growth_per_trim'] = [physical[row['a']]['rough_growth_per_trim'] for row in rows[:2]]
    if pair_slice_weights is not None:
        result['pair_slice_weights'] = list(pair_slice_weights)
    if physical_diagonal_only:
        result['physical_diagonal_only'] = True
    if exact_physical_endpoints:
        result['exact_physical_endpoints'] = True
    return result, route_words, components


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('--terminal-physical-exact', action='store_true')
    parser.add_argument('--budget', type=int, default=41000000)
    parser.add_argument('--marker-rectangle-cap', type=int, choices=(19,33), default=33)
    parser.add_argument('--gross-growth', action='store_true',
                        help='Use the minimum adjacent rough-mass increase from each shared parity panel.')
    parser.add_argument('--pair-slice-weights', nargs=4, type=int, metavar=('START0','END0','START1','END1'),
                        help='Select slices by their weighted signed endpoint refunds in each parity.')
    parser.add_argument('--physical-diagonal-only', action='store_true',
                        help='Use only diagonal boxes for the shared physical refund.')
    parser.add_argument('--exact-physical-endpoints', action='store_true',
                        help='Use actual integer physical receipts at all four parity endpoints.')
    parser.add_argument('--generate-routes', type=Path)
    parser.add_argument('--endpoint-components', type=Path,
                        help='Write the integer words in the four endpoint sums.')
    args = parser.parse_args()
    weights = args.pair_slice_weights
    if weights is not None and (min(weights) < 0 or not sum(weights[:2]) or not sum(weights[2:])):
        parser.error('each parity needs nonnegative slice weights with positive sum')
    result, words, components = check(args.source, args.terminal_physical_exact, args.budget,
                                     args.marker_rectangle_cap, args.gross_growth, pair_slice_weights=weights,
                                     physical_diagonal_only=args.physical_diagonal_only,
                                     exact_physical_endpoints=args.exact_physical_endpoints)
    if args.generate_routes is not None:
        stem = f"AdaptiveD9CompactBand{result['anchor']}Through{result['upper']}"
        lean_source = runpy.run_path(str(ROUTE_MIRROR))['lean_source']
        args.generate_routes.write_text(lean_source(words, f'OppermannP2.{stem}', result['anchor'],
                                                     'scripts/check_d9_signed_chord.py'))
    if args.endpoint_components is not None:
        args.endpoint_components.write_text(json.dumps(components, indent=2) + '\n')
    print(json.dumps(result, indent=2))
