"""Reproduce the compact D9 ledgers and their physical cofactor rows."""

import argparse
import csv
from functools import cache
from pathlib import Path
import runpy
import subprocess
from tempfile import TemporaryDirectory

import check_dyadic_fine as fine
import check_d9_lower_sliced as geometry
from check_d9_variable_frontier import compile_program, write_ledger
from check_dyadic_band import ARCHIVE, build_programs
from check_dyadic_profile import square_debit
from check_second_d9_weighted_cells import Q, ceil, choices, fraction, product, rectangle

Z = 193
MASTER = 7344
TOP = 252
PROJECT = Path(__file__).resolve().parent
ARCHIVED = PROJECT / 'data' / 'variable-d9' / '1983'
EXPECTED = {
    1981: (969, 8388901156290, 8710257633009, 322030018088, 4, 673541365),
    1982: (970, 8398427352438, 8719177499207, 322975224641, 4, 2225077868),
    1983: (970, 8389422222963, 8711037644009, 324774328717, 4, 3158907667),
    1984: (971, 8398883282829, 8722404734163, 325515267571, 4, 1993816233),
    1985: (971, 8389832762050, 8716673149188, 327126264911, 4, 285877769),
    1986: (972, 8399445620191, 8724454360681, 327743595183, 4, 2734854689),
    1987: (972, 8390457444014, 8718044797262, 329217335214, 4, 1629981962),
    1988: (973, 8399951351938, 8729496809604, 329658170577, 4, 112712907),
}
ROUGH = {
    1981: 8787940778861, 1982: 8787998416252, 1983: 8788055676323,
    1986: 8788225126832, 1987: 8788280857309, 1988: 8788336199394,
}


def orders_at(work, penalty):
    early = (PROJECT / 'data' / 'first-d9-analytic-orders.tsv').read_text().splitlines()[1:]
    tail = (PROJECT / 'data' / f'd9-variable-pair-orders-{penalty}.tsv').read_text().splitlines()[1:]
    fixed = ['\t'.join(fields[1:]) for line in early if (fields := line.split())[0] == str(penalty)]
    result = work / f'pair-orders-{penalty}.tsv'
    result.write_text('\n'.join(['orders\t625\t1\t280', *fixed, *tail]) + '\n')
    return result


def marker_orders_at(work, cutoff):
    base = PROJECT / 'data' / 'd9-variable-marker-orders.tsv'
    if cutoff <= 215:
        return base
    prefix = base.read_text().splitlines()[1:]
    suffix = (PROJECT / 'data' / 'd9-marker-orders-216-240.tsv').read_text().splitlines()[1:]
    if cutoff > 240:
        suffix += (PROJECT / 'data' / 'd9-marker-orders-241-248.tsv').read_text().splitlines()[1:]
    result = work / 'marker-orders.tsv'
    result.write_text('\n'.join([f'orders\t1001\t1\t{len(prefix) + len(suffix)}', *prefix, *suffix]) + '\n')
    return result


def profiles(program, cutoff, order, first, stride, sign):
    out = subprocess.check_output([program, str(cutoff), order, str(first), str(stride), str(sign)], text=True)
    return {(row[0], row[1]): row[2:] for line in out.splitlines() if (row := tuple(map(int, line.split())))}


def physical_program(work, source):
    original = (source / 'cofactors.cpp').read_text()
    for old, new in (
        ('argc!=6', 'argc!=7'),
        ('first=std::stoi(argv[4]),last=std::stoi(argv[5])',
         'first=std::stoi(argv[4]),last=std::stoi(argv[5]),shift=std::stoi(argv[6])'),
        ('8*K>16*A0+392', '8*(K+shift)>16*A0+392'),
        ('8*s-16*A0', '8*(s+shift)-16*A0'),
        ('Word m=qt(U,a)+qt(79*Wide(U),Wide(a)*a*a)-U/(2*a*a);',
         'constexpr std::array<Word,8> root{1000,1090,1189,1296,1414,1542,1681,1834};\n'
         '      const Word e=100<=a && a<248 ? 63*a*1000 : 78;\n'
         '      const Word d=100<=a && a<248 ? 4000*root[a%8]*(Word(1)<<(a/8)) : a*a*a;\n'
         '      const Word k=3*a*a*a;\n'
         '      const Word m=qt(U,a)+qt(Wide(U)*(d+k*e),Wide(k)*d)-U/(2*a*a);'),
    ):
        if original.count(old) != 1:
            raise ValueError(f'changed cofactor recurrence near {old!r}')
        original = original.replace(old, new)
    cpp = work / 'compact-cofactors.cpp'
    cpp.write_text(original)
    program = work / 'cofactors-compact'
    subprocess.run(['c++', '-std=c++20', '-O3', '-I', source, cpp, '-o', program], check=True)
    subprocess.run([work / 'wheel_corners', '2310', work / 'wheel.bin'], check=True)
    return program


def physical_rows(work, program, anchor, cutoff=Z, width_cap=3999, expected_rough=None):
    shift = 2*(MASTER-anchor)+16
    raw_width = min(width_cap, 2*MASTER+49-shift)
    width = 4*((raw_width-1)//4)+1
    path = work / 'compact.lanes'
    with path.open('wb') as out:
        subprocess.run([program, work / 'wheel.bin', str(MASTER), str(raw_width), str(cutoff), str(TOP), str(shift)],
                       stdout=out, check=True)
    raw = geometry.read_words(path)
    if len(raw) != (TOP - cutoff + 1) * 2 * raw_width:
        raise ValueError(f'unexpected cofactor table width at anchor {anchor}')
    if expected_rough is not None and Q-raw[raw_width] != expected_rough:
        raise ValueError(f'unexpected exact physical row at anchor {anchor}')
    words = tuple(raw[lane*raw_width+((s+3)//4)*4]
                  for lane in range(len(raw)//raw_width) for s in range(width))
    return width, words


def mark_mass(lo, hi, y):
    a, b = 4*lo, 4*hi
    d = b-a
    return max(0, ceil(Q*d, a)-Q*d*d//(2*a*a)+ceil(Q*d**3, 3*a**3)
               +ceil(63*a*Q, 8000*2**(a//32))-Q*d//(4*y))


def mark_rectangle(i, r, rho, method, lag, height, price=rectangle):
    return min((price(i, r, rho, m, k, height) for m, k in choices(i, r, method, lag)),
               key=lambda row: (row[-1], row[1], row[2]))


def markers(model, words, weighted, height, y, cutoff=Z, archived=ARCHIVED, price=mark_rectangle,
            *, analytic_end=None):
    plans, cells = {}, []
    for text in (archived/'markers.tsv').read_text().splitlines():
        tag, *raw = text.split()
        if tag == 'cell':
            _, r, _, method, lag, *_ = map(int, raw)
            cells.append((r, method, lag))
        else:
            i, level, end, early, _, _ = map(int, raw)
            plans[i] = level, end, early, tuple(cells)
            cells.clear()
    norm = fraction(309*cutoff, 500)
    witness, costs = [], []
    for i in range(cutoff//4, (y-1)//4+1):
        lo, hi = max(cutoff, 4*i), min(y, 4*(i+1))
        physical = fine.fine_mark_bound(words, 0, lo, hi, y, weighted)
        if analytic_end is not None and i > analytic_end:
            costs.append((i, physical, 0))
            continue
        if i not in plans:
            if analytic_end is not None:
                raise ValueError(f'missing fixed analytic marker column {i} at height {height}')
            costs.append((i, physical, 0))
            continue
        level, end, early, cells = plans[i]
        error, *support = model[cutoff, level]
        harmonic = product(mark_mass(lo, hi, y), Q+error)
        piece, spatial = [], early*product(norm, 1)
        for r, method, lag in cells:
            cap = Q if r < 15 else fraction(623, 1000)
            slack = end-r
            rho = min(cap, support[slack-1]) if 1 <= slack <= 15 else cap
            word = price(i, r, rho, method, lag, height)
            spatial += product(norm, word[-1])
            piece.append(('cell', i, r, *word))
        spatial = product(fraction(y-lo, y), spatial)
        if analytic_end is None and physical <= harmonic+spatial:
            costs.append((i, physical, 0))
        else:
            costs.append((i, harmonic+spatial, 1))
            witness.extend(piece)
            witness.append(('column', i, level, end, early, harmonic, spatial))
    return witness, costs


@cache
def fine_lower(s):
    q = s-1
    return max(0, Q//q-ceil(Q, 2*q*q)-ceil(63*q*Q, 16000*2**(q//32)))


def analytic_refund_terms(p, q, error, j, y, cutoff=Z):
    cut = 4*(p+1)
    left = [sum(fine_lower(s+1) for s in range(4*max(cutoff, 4*p), 16*p+d)) for d in range(1, 17)]
    right = [sum(fine_lower(s+1) for s in range(16*q, 16*q+d)) for d in range(1, 17)]

    def payable(l, r):
        main = l*r*cutoff*27**4//(Q*cut*(27**4+11))
        return main*(Q-min(Q, error))//Q

    yield payable(left[-1], right[-1]), j-y-4*(p+q+2), 1
    yield from ((payable(w,right[-1]),1,4) for w in left[:-1])
    yield from ((payable(left[-1],w),1,4) for w in right[:-1])


def analytic_refund(p, q, error, spatial, j, y, cutoff=Z):
    return sum(max(0,mass-spatial)*weight//(denominator*y)
               for mass,weight,denominator in analytic_refund_terms(p,q,error,j,y,cutoff))


def pairs(models, words, height, j, y, cutoff=Z, archived=ARCHIVED, last_bit=None, *, retain_pairs=()):
    physical = fine.fine_physical_refunds(words, cutoff, 0, j, cutoff, y)
    analytic, witnesses = {}, []
    with (archived/'pairs.tsv').open() as src:
        for raw in csv.DictReader(src, delimiter='\t'):
            p, q, level, penalty = (int(raw[key]) for key in ('p', 'q', 'level', 'penalty'))
            if y+4*(p+q+2) >= j or 4*(p+1) < cutoff or (last_bit is not None and p > last_bit):
                continue
            error, *support = models[penalty][4*(p+1), level]
            density = [min(fraction(623, 1000), w) for w in support]
            spatial = geometry.spatial(height, p, q, level, density)
            charge = analytic_refund(p, q, error, spatial, j, y, cutoff)
            analytic[p, q] = charge
            if physical.get((p, q), 0) < charge or (p, q) in retain_pairs:
                tags = [f'{3 if d<w else 0},{d}' for d, w in zip(density, support)]
                witnesses.append((p, q, level, penalty, error, spatial, *tags))
    box_rows = [(p, q, max(physical.get((p, q), 0), analytic.get((p, q), 0)),
                 physical.get((p, q), 0), analytic.get((p, q), 0))
                for p, q in sorted(set(physical) | set(analytic))]
    return witnesses, box_rows


def setup(work):
    source = build_programs(work, ARCHIVE, ('wheel_corners',))
    engine = compile_program(work, source, 'd9_compact_profiles')
    pair_models = {penalty: profiles(engine, 280, orders_at(work, penalty), 192, 8, 0) for penalty in (0, 16)}
    cofactor_program = physical_program(work, source)
    weighted = runpy.run_path(str(source/'terminal.py'))['weighted']
    fine.TOP, fine.fine_lower_mass = TOP, fine_lower
    return engine, pair_models, cofactor_program, weighted


def replay(output, heights):
    geometry.Z = Z
    with TemporaryDirectory(prefix='oppermann-d9-compact-') as tmp:
        work = Path(tmp)
        engine, pair_models, cofactor_program, weighted = setup(work)
        marker_model = profiles(engine, Z, PROJECT/'data'/'d9-variable-marker-orders.tsv', Z, 1, 1)

        @cache
        def rows_at(anchor):
            return physical_rows(work, cofactor_program, anchor, expected_rough=ROUGH[anchor])

        for height in heights:
            target = output if len(heights) == 1 else output / str(height)
            anchor = height if height in ROUGH else 1983
            fine.WIDTH, words = rows_at(anchor)
            replay_cell(target, height, anchor, words, weighted, marker_model, pair_models)


def replay_cell(output, height, anchor, words, weighted, marker_model, pair_models):
    y, *expected = EXPECTED[height]
    j = height + 1
    mark_rows, mark_costs = markers(marker_model, words, weighted, height, y)
    pair_rows, pair_costs = pairs(pair_models, words, height, j, y)
    summary = cell_summary(height, j, y, Z, words, mark_costs, pair_costs)
    exact = [summary[key] for key in ('gross', 'marked', 'refund', 'debit', 'margin')]
    if exact != expected:
        raise ValueError(f'compact ledger at {height} changed from {expected} to {exact}')
    if anchor != 1983:
        summary.update(table_anchor=anchor, rough=Q-words[fine.WIDTH], width=fine.WIDTH)
    output.mkdir(parents=True, exist_ok=True)
    write_ledger(output, mark_rows, mark_costs, (summary, pair_costs, pair_rows))
    print(f'height {height}, J={j}, Y={y}, Z={Z}, margin {summary["margin"]}')


def cell_summary(height, j, y, cutoff, words, mark_costs, pair_costs):
    gross = (Q-words[fine.WIDTH])*(Q*(3*y-j)//y)//Q
    marked = sum(r[1] for r in mark_costs)
    refund = sum(r[2] for r in pair_costs)
    debit = square_debit(height, cutoff)
    return dict(a=height, J=j, Y=y, Z=cutoff, gross=gross, marked=marked, refund=refund, debit=debit,
                margin=gross-marked+refund-debit, lower=geometry.endpoint(height), upper=geometry.endpoint(j)-1)


def replay_frontier(output, start, stop, additional_plans=None):
    archives = ARCHIVED.parent
    with (archives/'frontier-1985-2210.tsv').open() as file:
        records = [dict((key, int(value)) for key, value in record.items())
                   for record in csv.DictReader(file, delimiter='\t')]
    plans = {int(path.name): path for path in archives.iterdir() if path.is_dir()}
    if additional_plans is not None:
        plans.update((int(path.name), path) for path in additional_plans.iterdir() if path.is_dir())
    output.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix='oppermann-d9-compact-frontier-') as tmp:
        work = Path(tmp)
        engine, pair_models, cofactor_program, weighted = setup(work)

        @cache
        def marks_at(cutoff):
            return profiles(engine, cutoff, PROJECT/'data'/'d9-variable-marker-orders.tsv', cutoff, 1, 1)

        for height in range(start, stop):
            source = next(row for row in reversed(records) if row['a'] <= height)
            geometry.Z = cutoff = source['Z']
            trim = source['Y']+(height-source['a'])//2
            archived = plans[min(plans, key=lambda a: (abs(a-height), a))]
            fine.WIDTH, words = physical_rows(work, cofactor_program, height, cutoff, width_cap=2*MASTER+49)
            best = {}
            for y in range(trim-5, trim+4):
                if 4*y >= fine.WIDTH:
                    continue
                try:
                    mark_rows, mark_costs = markers(marks_at(cutoff), words, weighted, height, y, cutoff, archived)
                except ValueError:
                    continue
                for j in range(height+1, min(height+3, 3*y-1, cutoff+2*y)+1):
                    if j < 2*y:
                        continue
                    try:
                        pair_rows, pair_costs = pairs(pair_models, words, height, j, y, cutoff, archived, last_bit=66)
                    except ValueError:
                        continue
                    summary = cell_summary(height, j, y, cutoff, words, mark_costs, pair_costs)
                    summary.update(table_anchor=height, rough=Q-words[fine.WIDTH], width=fine.WIDTH)
                    if j not in best or best[j][0]['margin'] < summary['margin']:
                        best[j] = summary, mark_rows, mark_costs, pair_rows, pair_costs
            if not best:
                print(f'height {height}, Z={cutoff}, no valid compact rows', flush=True)
            for j, (summary, mark_rows, mark_costs, pair_rows, pair_costs) in sorted(best.items()):
                margin = summary['margin']
                print(f'height {height}, J={j}, Y={summary["Y"]}, Z={cutoff}, width {fine.WIDTH}, '
                      f'gross {summary["gross"]}, marked {summary["marked"]}, refund {summary["refund"]}, '
                      f'debit {summary["debit"]}, margin {margin}', flush=True)
                if margin > 0:
                    write_ledger(output/f'{height}-{j}', mark_rows, mark_costs, (summary, pair_costs, pair_rows))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--height', choices=EXPECTED, type=int, action='append',
                      help='Quarter-height cell to replay. Multiple cells get separate output subdirectories.')
    mode.add_argument('--frontier', type=int, nargs=2, metavar=('START', 'STOP'),
                      help='Search compact candidate spans from START up to but excluding STOP.')
    parser.add_argument('--frontier-plans', type=Path,
                        help='Additional proposal rows generated by check_d9_variable_frontier.py.')
    arguments = parser.parse_args()
    if arguments.frontier is None:
        if arguments.frontier_plans is not None:
            parser.error('--frontier-plans requires --frontier')
        replay(arguments.output, arguments.height or [1983])
    else:
        start, stop = arguments.frontier
        if not 1985 <= start < stop <= 2210:
            parser.error('require 1985 <= START < STOP <= 2210')
        replay_frontier(arguments.output, start, stop, arguments.frontier_plans)
