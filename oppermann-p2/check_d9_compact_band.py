"""Replay a D9 height band with two shared physical panels and one profile plan."""

import argparse
from collections import defaultdict
import csv
from functools import cache
from fractions import Fraction
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_d9_compact_cell as compact
from check_second_d9_weighted_cells import power, product, rectangle


class PanelReadout:
    def __init__(self, width, words, shift):
        self.panel_width = width
        self.words = words
        self.shift = shift
        self.width = width-shift

    def __getitem__(self, index):
        lane, address = divmod(index, self.width)
        return self.words[lane*self.panel_width+self.shift+address]


def marker_price(anchor, exact_registry, rectangle_bound=rectangle):
    base_rows = {}

    @cache
    def base(i, r, density, method, lag):
        row = compact.mark_rectangle(i, r, density, method, lag, anchor, rectangle_bound)
        base_rows[i, r] = row
        return row

    def shifted(i, r, density, method, lag, height):
        _, chosen, length, *_ = base(i, r, density, method, lag)
        if exact_registry:
            return rectangle_bound(i, r, density, chosen, length, height)
        delta = height-anchor
        slopes = iter((1, 1) if chosen == 0 else (1, 3, 5, 0, 0))

        def scale_power(exponent, denominator):
            shift = next(slopes)*delta
            return product(power(exponent+shift, denominator), power(-shift, denominator))

        return rectangle_bound(i, r, density, chosen, length, height, scale_power)

    return shifted, base_rows


def power_registry(path, anchor, span, rectangles, rectangle_bound=rectangle):
    words = {}
    requests = 0

    def record(exponent, denominator):
        nonlocal requests
        requests += 1
        normalized = exponent*(32//denominator)
        if normalized not in words:
            words[normalized] = power(normalized, 32)
        return words[normalized]

    for height in range(anchor, anchor+span):
        for i, r, rho, method, lag in rectangles:
            rectangle_bound(i, r, rho, method, lag, height, record)
    with path.open('w') as file:
        writer = csv.writer(file, delimiter='\t', lineterminator='\n')
        writer.writerow(('exponent_over_32', 'upper_word'))
        writer.writerows(sorted(words.items()))
    return requests, len(words)


def replay(output, anchor, span, cutoff, trim, archived, exact_registry=False, end_pair_receipts=None,
           *, analytic_end=None, retain_pairs=frozenset(), rectangle_bound=rectangle):
    compact.geometry.Z = cutoff
    summary_rows = []
    marker_shapes = {}
    pair_shapes = {}
    pair_boxes = set()
    mark_readouts = []
    pair_readouts = []
    end_choices = None
    if end_pair_receipts is not None:
        end_choices = [dict(),dict()]
        with end_pair_receipts.open() as file:
            for r in csv.DictReader(file, delimiter='\t'):
                k,p,q,analytic = (int(r[field]) for field in ('k','p','q','analytic'))
                if k in (span-2,span-1):
                    end_choices[k%2][p,q] = bool(analytic)
        if not all(end_choices):
            raise ValueError('both parity endpoints need pair receipts')
    charge, base_rows = marker_price(anchor, exact_registry, rectangle_bound)
    with TemporaryDirectory(prefix='oppermann-d9-band-') as tmp:
        work = Path(tmp)
        engine, pair_models, program, weighted = compact.setup(work)
        mark_model = compact.profiles(engine, cutoff, compact.marker_orders_at(work, cutoff), cutoff, 1, 1)

        def physical(height):
            return compact.physical_rows(work, program, height, cutoff, width_cap=2*compact.MASTER+49)

        panel_heights = (anchor+span-1, anchor+span)
        panels = {height%2: (height,*physical(height)) for height in panel_heights}

        def readout(height):
            panel_height, width, words = panels[height%2]
            return PanelReadout(width, words, 2*(panel_height-height))

        for probe in (anchor, anchor+span//2):
            view = readout(probe)
            width, words = physical(probe)
            if view.width != width or any(view[i] != word for i, word in enumerate(words)):
                raise ValueError(f'physical panel mismatch at height {probe}')

        for delta in range(span+1):
            height, y, j = anchor+delta, trim+delta//2, anchor+delta+1
            words = readout(height)
            compact.fine.WIDTH = words.width
            if not (2*y <= j < 3*y and j <= cutoff+2*y and 4*y < words.width):
                raise ValueError(f'invalid band shape at height {height}, J={j}, Y={y}, Z={cutoff}')
            marks, mark_costs = compact.markers(mark_model, words, weighted, height, y, cutoff, archived, charge,
                                               analytic_end=analytic_end)
            choices, pair_costs = compact.pairs(pair_models, words, height, j, y, cutoff, archived,
                                               last_bit=66, retain_pairs=retain_pairs)
            branches = {(p,q): analytic>physical for p,q,_,physical,analytic in pair_costs}
            if end_choices is not None:
                branches = end_choices[delta%2]
                pair_costs = [(p,q,analytic if branches[p,q] else physical,physical,analytic)
                              for p,q,_,physical,analytic in pair_costs if (p,q) in branches]
            summary = compact.cell_summary(height, j, y, cutoff, words, mark_costs, pair_costs)
            summary.update(width=words.width, rough=compact.Q-words[words.width], square_anchor=height,
                           height_factors=[power(-delta,8), power(-delta,4), power(-3*delta,32), power(-5*delta,32)])
            summary_rows.append(summary)
            print(f'height {height}, J={j}, Y={y}, gross {summary["gross"]}, marked {summary["marked"]}, '
                  f'refund {summary["refund"]}, debit {summary["debit"]}, margin {summary["margin"]}', flush=True)
            if delta == span:
                break
            if summary['margin'] <= 0:
                raise ValueError(f'nonpositive claimed band margin at height {height}')
            mark_readouts.extend((delta,i,bill,analytic) for i,bill,analytic in mark_costs)
            pair_readouts.extend((delta,p,q,bill,int(branches[p,q]))
                                 for p,q,bill,_,_ in pair_costs)
            cells = []
            for tag, i, *rest in marks:
                if tag == 'cell':
                    r, *_ = rest
                    cells.append(('cell', i, r, *base_rows[i, r]))
                else:
                    marker_shapes.setdefault(i, (*cells, (tag, i, *rest)))
                    cells.clear()
            for p, q, *choice in choices:
                pair_shapes.setdefault((p,q), (p,q,*choice))
            pair_boxes.update((p,q) for p,q,*_ in pair_costs)

    if missing := retain_pairs.difference(pair_shapes):
        raise ValueError(f'no analytic profile retained for {sorted(missing)}')
    output.mkdir(parents=True, exist_ok=True)
    rectangles = []
    with (output/'markers.tsv').open('w') as file:
        for _, rows in sorted(marker_shapes.items()):
            for row in rows:
                print(*row, sep='\t', file=file)
                if row[0] == 'cell':
                    rectangles.append(row[1:6])
    power_requests, distinct_powers = power_registry(output/'powers.tsv', anchor, span, rectangles, rectangle_bound)
    with (output/'pairs.tsv').open('w') as file:
        writer = csv.writer(file, delimiter='\t', lineterminator='\n')
        writer.writerow(('p','q','level','penalty','error','spatial', *(f'profile_{i}' for i in range(1,16))))
        writer.writerows(choice for _, choice in sorted(pair_shapes.items()))
    with (output/'mark-readouts.tsv').open('w') as file:
        writer = csv.writer(file, delimiter='\t', lineterminator='\n')
        writer.writerow(('k','i','bill','analytic'))
        writer.writerows(mark_readouts)
    with (output/'pair-readouts.tsv').open('w') as file:
        writer = csv.writer(file, delimiter='\t', lineterminator='\n')
        writer.writerow(('k','p','q','bill','analytic'))
        writer.writerows(pair_readouts)
    result = dict(anchor=anchor, upper=anchor+span, cutoff=cutoff, trim=trim,
                  panel_heights=panel_heights, marker_shapes=len(marker_shapes), pair_shapes=len(pair_shapes),
                  pair_boxes=sorted(pair_boxes),
                  power_requests=power_requests, distinct_powers=distinct_powers,
                  margin=min(row['margin'] for row in summary_rows[:-1]), rows=summary_rows)
    if exact_registry:
        result.update(exact_registry=True)
    (output/'summary.json').write_text(json.dumps(result, indent=2)+'\n')


def parity_chords(source):
    """Compare exact cleared receipts to the chords within each parity."""
    summary = json.loads((source/'summary.json').read_text())
    rows = summary['rows'][:-1]
    receipts = defaultdict(int)
    for label in ('mark', 'pair'):
        with (source/f'{label}-readouts.tsv').open() as file:
            for entry in csv.DictReader(file, delimiter='\t'):
                k, bill, analytic = (int(entry[field]) for field in ('k','bill','analytic'))
                receipts[k,label,analytic] += rows[k]['Y']*bill
    physical = [row['Y']*(row['gross']-row['debit'])-receipts[k,'mark',0]+receipts[k,'pair',0]
                for k,row in enumerate(rows)]
    analytic = [receipts[k,'mark',1]-receipts[k,'pair',1] for k in range(len(rows))]
    for k,row in enumerate(rows):
        lo = k%2
        hi = lo+2*((len(rows)-1-lo)//2)
        span = hi-lo
        if not span:
            raise ValueError('a chord needs two rows of each parity')

        def chord(values):
            return (hi-k)*values[lo]+(k-lo)*values[hi]

        phys, ana = chord(physical), chord(analytic)
        yield {
            'a': row['a'], 'Y': row['Y'], 'parity_span': span,
            'cleared_physical': physical[k], 'cleared_analytic': analytic[k],
            'physical_above_chord_times_span': span*physical[k]-phys,
            'analytic_below_chord_times_span': ana-span*analytic[k],
            'chord_margin_floor': (phys-ana)//(span*row['Y']),
        }


def parity_physical(source, terminal_prices=False, mark_tapes=False, *, frozen_refund=False, gross_growth=False,
                    physical_diagonal_only=False):
    """Bound physical receipts from two endpoint evaluations per parity."""
    summary = json.loads((source/'summary.json').read_text())
    rows = summary['rows'][:-1]
    z = summary['cutoff']
    scale = compact.Q
    chords = {row['a']: row for row in parity_chords(source)}
    gap = defaultdict(set)
    for kind, keys in (('mark',('i',)),('pair',('p','q'))):
        with (source/f'{kind}-readouts.tsv').open() as file:
            for r in csv.DictReader(file, delimiter='\t'):
                if not int(r['analytic']):
                    gap[int(r['k']),kind].add(tuple(int(r[key]) for key in keys))
    mark_start = min(i for k in range(len(rows)) for i, in gap[k,'mark'])
    for k,row in enumerate(rows):
        if gap[k,'mark'] != {(i,) for i in range(mark_start,(row['Y']-1)//4+1)}:
            raise ValueError('physical marks must form a suffix in every row')
    boxes = [set.intersection(*(gap[k,'pair'] for k in range(parity,len(rows),2)))
             for parity in (0,1)]
    if physical_diagonal_only:
        boxes = [{(p,q) for p,q in selected if p==q} for selected in boxes]

    with TemporaryDirectory(prefix='oppermann-parity-physical-') as tmp:
        work = Path(tmp)
        archive = compact.build_programs(work, compact.ARCHIVE, ('wheel_corners',))
        program = compact.physical_program(work, archive)
        compact.fine.TOP = compact.TOP
        compact.fine.fine_lower_mass = compact.fine_lower
        panels = {a%2: (a,*compact.physical_rows(work,program,a,z,width_cap=2*compact.MASTER+49))
                  for a in summary['panel_heights']}
        for parity in (0,1):
            indices = list(range(parity,len(rows),2))
            first, last = (rows[indices[i]] for i in (0,-1))
            start, end = first['Y'], last['Y']
            if end <= start or any(row['J']-first['J'] != 2*(row['Y']-start) or
                                   row['a']-first['a'] != 2*(row['Y']-start)
                                   for row in (rows[i] for i in indices)):
                raise ValueError('the ceiling and trim must be affine within each parity')
            pane, width, words = panels[first['a']%2]
            original = PanelReadout(width,words,2*(pane-first['a']))
            late = PanelReadout(width,words,2*(pane-last['a']))
            q0 = 4*mark_start
            if mark_tapes:
                packed = sum(late[4*(q+1)] << (160*i) for i,q in enumerate(range(q0,end)))
                yield {'a':first['a'],'panel':pane,'start':late.shift//4+q0+1,
                       'count':end-q0,'tape':hex(packed)}
                continue
            base = scale-original[original.width]
            gross_step = 0
            if gross_growth:
                rough = []
                for k in indices:
                    view = PanelReadout(width, words, 2*(pane-rows[k]['a']))
                    rough.append(scale-view[view.width])
                gross_step = min(later-earlier for earlier,later in zip(rough,rough[1:]))
                if gross_step < 0:
                    raise ValueError('physical rough mass decreased in the shared panel')
            if not all(16*(q+1) <= 4*start and
                       16*(p+1)+16*(q+1) < min(original.width,4*(first['J']-start))
                       for p,q in boxes[parity]):
                raise ValueError('a frozen refund tile changes its geometry')
            max_tiles = 256*len(boxes[parity])

            def fixed_refund(row, panel):
                compact.fine.WIDTH = panel.width
                credit = compact.fine.fine_physical_refunds(panel,z,0,row['J'],z,row['Y'])
                return {box: row['Y']*credit.get(box,0) for box in boxes[parity]}

            def mark_word(y, d, smallest_q):
                """The normalized floor branch with rational mass and explicit rounding."""
                value = 0
                for u in range(4):
                    # In a parity class this reads the original address 4*(Y-d)+u+1.
                    c = scale+late[4*(end-d)+u+1]
                    a = 4*(y-d)+u
                    D = Fraction(4*d-u,4)
                    L = 69*(4*smallest_q+u)//1600
                    mass = (scale*((D-Fraction(1,8))/a+(Fraction(1,12)-D/2)/a**2+D/(3*a**3))
                            +end*(Fraction(650*scale,L**5)+4))
                    value += max(0,mass)*Fraction(c,scale)+end*(1+Fraction(c,scale))
                return value

            common_count = start-q0
            leading = [sum(mark_word(y,d,start-d) for d in range(1,common_count+1))
                       for y in (start,end)]
            extras = [mark_word(q0+d,d,q0) for d in range(common_count+1,end-q0+1)]
            added_per_step = max(sum(extras[:m])/m for m in range(1,len(extras)+1))
            refund = [fixed_refund(row,original) for row in (first,last)]
            initial, terminal = (sum(words.values()) for words in refund)
            # A tile with initial gap g receives at least 1+4*(Y-start)/g
            # times its initial cleared credit before the new downward rounding.
            frozen = sum(Fraction(amount, 4*(first['J']-start)-16*(p+q)-2)
                         for (p,q),amount in refund[0].items())
            for k in indices:
                row = rows[k]
                y, j = row['Y'], row['J']
                t = Fraction(y-start,end-start)
                marked = (1-t)*leading[0]+t*leading[1]+(y-start)*added_per_step
                gross = (base+(y-start)*gross_step)*(3*y-j)-2*y
                credit = (initial+4*(y-start)*frozen if frozen_refund else (1-t)*initial+t*terminal)-max_tiles*y
                if terminal_prices and k == indices[-1]:
                    gross = (scale-late[late.width])*(3*y-j)-2*y
                    credit = sum(fixed_refund(row,late).values())
                physical = gross-marked+credit-y*row['debit']
                chord = chords[row['a']]
                analytic = chord['cleared_analytic']+Fraction(chord['analytic_below_chord_times_span'],chord['parity_span'])
                result = {'a':row['a'],'Y':y,'fixed_gross_lower':gross,'marks_upper':-(-marked//1),
                          'fixed_refund_lower':credit//1,'physical_lower':physical//1,
                          'margin_with_numeric_analytic_chord':(physical-analytic)//y}
                if gross_growth:
                    result['rough_growth_per_trim'] = gross_step
                yield result


def parity_analytic(source):
    """Measure the cost of a common D6 orientation and refund slice selection."""
    summary = json.loads((source/'summary.json').read_text())
    rows = summary['rows'][:-1]
    cutoff = summary['cutoff']
    with (source/'pairs.tsv').open() as file:
        profiles = {(int(r['p']),int(r['q'])): (
            int(r['level']),int(r['error']),[int(r[f'profile_{i}'].split(',')[1]) for i in range(1,16)])
            for r in csv.DictReader(file, delimiter='\t')}
    receipts = defaultdict(dict)
    with (source/'pair-readouts.tsv').open() as file:
        for row in csv.DictReader(file, delimiter='\t'):
            k,p,q,bill,side = (int(row[name]) for name in ('k','p','q','bill','analytic'))
            receipts[k][p,q] = bill, side
    compact.geometry.Z = cutoff

    def spatial(k, p, q, level, profile):
        return compact.geometry.spatial(rows[k]['a'],p,q,level,profile,selection_height=rows[k%2]['a'])

    for k,row in enumerate(rows):
        final = k%2+2*((len(rows)-1-k%2)//2)
        orientation_loss = signed_loss = selected = 0
        for (p,q),(_,side) in receipts[final].items():
            if not side:
                continue
            level,error,profile = profiles[p,q]
            here = spatial(k,p,q,level,profile)
            end = spatial(final,p,q,level,profile)
            bill = receipts[k].get((p,q),(0,0))[0]
            terms = list(compact.analytic_refund_terms(p,q,error,row['J'],row['Y'],cutoff))
            selected += sum(harmonic > end for harmonic,_,_ in terms)
            typical = sum(max(0,harmonic-here)*weight//(den*row['Y']) for harmonic,weight,den in terms)
            signed = sum((harmonic-here)*weight//(den*row['Y'])
                         for harmonic,weight,den in terms if harmonic > end)
            orientation_loss += bill-typical
            signed_loss += bill-signed
        yield {'a':row['a'],'orientation_refund_loss':orientation_loss,
               'signed_slice_refund_loss':signed_loss,'selected_slices':selected}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--height', type=int)
    parser.add_argument('--span', type=int)
    parser.add_argument('--cutoff', type=int, choices=range(192,249))
    parser.add_argument('--trim', type=int)
    parser.add_argument('--plan', type=Path)
    parser.add_argument('--exact-registry', action='store_true',
                        help='Use the exact normalized power entries instead of multiplying rounded endpoint factors.')
    parser.add_argument('--end-pair-receipts', type=Path,
                        help='Fix the refund branch of each parity to the last row in this pair-readouts file.')
    parser.add_argument('--retain-pair', nargs=2, type=int, action='append', default=[], metavar=('P','Q'),
                        help='Keep this analytic profile even when its physical refund is larger.')
    parser.add_argument('--analytic-mark-end', type=int,
                        help='Use analytic marker prices through this column in every row.')
    parity_mode = parser.add_mutually_exclusive_group()
    parity_mode.add_argument('--parity-chords', action='store_true',
                             help='Compare saved receipts to their parity chords without generating new data.')
    parity_mode.add_argument('--parity-physical', action='store_true',
                             help='Evaluate endpoint bounds for the physical part of an existing band.')
    parity_mode.add_argument('--parity-analytic', action='store_true',
                             help='Measure the refund cost of fixed D6 orientations and slice sets.')
    parser.add_argument('--terminal-physical-exact', action='store_true',
                        help='Use the last physical address for gross and pair credits at each parity endpoint.')
    parser.add_argument('--frozen-physical-refund', action='store_true',
                        help='Lower-bound pair credits from initial receipts with affine tile-gap growth.')
    parser.add_argument('--mark-tapes', action='store_true',
                        help='Export the two packed physical mark slices for the kernel checker.')
    args = parser.parse_args()
    if (args.terminal_physical_exact or args.frozen_physical_refund or args.mark_tapes) and not args.parity_physical:
        parser.error('physical price and tape options require --parity-physical')
    if args.parity_chords:
        print(json.dumps(list(parity_chords(args.output)), indent=2))
    elif args.parity_physical:
        print(json.dumps(sorted(parity_physical(args.output,args.terminal_physical_exact,args.mark_tapes,
                                                frozen_refund=args.frozen_physical_refund),
                                key=lambda row: row['a']), indent=2))
    elif args.parity_analytic:
        print(json.dumps(list(parity_analytic(args.output)), indent=2))
    else:
        if None in (args.height,args.span,args.cutoff,args.trim,args.plan):
            parser.error('generating a band requires --height, --span, --cutoff, --trim and --plan')
        if args.span <= 0 or args.height < 1956:
            parser.error('require a positive span and a start at or above 1956')
        replay(args.output, args.height, args.span, args.cutoff, args.trim, args.plan,
               args.exact_registry, args.end_pair_receipts, analytic_end=args.analytic_mark_end,
               retain_pairs=frozenset(map(tuple, args.retain_pair)))
