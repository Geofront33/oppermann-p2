"""Exact lower D9 arithmetic from the bundled journal archive.

The optional reprice search supplies diagnostic replacement candidates.
Use --lean-output to generate source fixtures from the replayed words
and the checked Cell1950 proof outline.
"""
import argparse
import csv
import hashlib
import json
import os
import re
from pathlib import Path
import runpy
import struct
import subprocess
from tempfile import TemporaryDirectory

import check_dyadic_fine as fine
import check_dyadic_pair as coarse
from check_dyadic_band import ARCHIVE, build_programs, write_lanes
from check_dyadic_profile import RATIO, lower_mass, square_debit
from check_second_d9_weighted_cells import Q, ceil, fraction, power, product, scale, sqrt_word
from check_d9_repriced_columns import replay


PROJECT = Path(__file__).resolve().parent
Z = 190
PLANS = {1948: (1, 64), 1949: (4, 0)}
WIDTH, MASTER, TOP = 3945, 7344, 252


def grid(exponent):
    integer, residue = divmod(exponent, 128)
    word = power(residue, 128)
    if integer >= 0:
        return word << integer
    if integer <= -44:
        return 1
    return ceil(word, 1 << -integer)


def box(a, p, t, rho, tau, left):
    diagonal = 8 * (p + t) - 4 * p - a
    positive = 32 * (p + t) - 16 * t - 3 * a
    negative = 32 * (p + t) - 5 * a
    if max(4 * diagonal, positive, negative) > 128:
        return None
    d = scale(grid(16 * diagonal), 255, 100)
    u = scale(grid(4 * positive), 66, 10)
    v = scale(grid(4 * negative), 2782, 100)
    if left:
        d, u, v = scale(d, 77, 100), scale(u, 62, 100), scale(v, 71, 100)
    r = sqrt_word(rho)
    bound = product(sqrt_word(product(rho, tau)), d + product(r, u) + product(sqrt_word(r), v))
    return bound if left else scale(bound, 77, 100)


def spatial(a, p, q, level, profile, *, selection_height=None):
    select = a if selection_height is None else selection_height
    if select > a:
        raise ValueError('the price height must be at or above the selection height')
    rho, tau = fraction(1001, 690*p), fraction(1001, 690*q)
    last = q + level // 4

    def directed(u, v, density, other, side):
        anchor = box(select,u,v,density,other,side)
        if anchor is None:
            return None
        return anchor, anchor if a == select else box(a,u,v,density,other,side)

    def available_min(*values):
        return min((v for v in values if v is not None),key=lambda v: v[0])

    def shrink(value, num, den):
        return None if value is None else tuple(scale(w,num,den) for w in value)

    def together(lo, hi):
        return None if lo is None or hi is None else tuple(x+y for x,y in zip(lo,hi))

    t = last - 15
    prefix = available_min(shrink(directed(p,t,rho,tau,True),867,1000), directed(t,p,tau,rho,False))
    total = scale(prefix[1],7,2)
    for k, density in enumerate(profile, 1):
        if density == 0:
            continue
        t = last-k
        axis = product(tau,density)
        half = ceil(axis,2)
        ll, lr = directed(p,t,rho,axis,True), directed(t,p,axis,rho,False)
        hl, hr = directed(p,t+1,rho,half,True), directed(t+1,p,half,rho,False)
        total += available_min(together(available_min(ll,lr),available_min(hl,hr)),
                               shrink(together(ll,hl),72*867,100000), shrink(together(lr,hr),72,100))[1]
    return product(fraction(62*Z,100),total)


def reciprocal_mass(q, denominator):
    log_lo = 69*q//(100*denominator)
    error = (ceil(5*Q, (2**23)*log_lo) if q < 63*denominator
             else ceil(4*Q, log_lo**5))
    return max(0, Q//q-ceil(Q,2*q*q)-error)


def price_parts(p, q, e, s, step, Y, J, z=Z):
    cut = 4*(p+1)
    left, right = max(z,4*p), 4*q
    top = 4*(q+1)

    def selected_mass(m,l):
        harmonic = m*l*z*27**4//(Q*cut*(27**4+11))
        return max(0,harmonic*(Q-e)//Q-s)

    p0 = sum(reciprocal_mass(k,4) for k in range(left,cut))
    q0 = sum(reciprocal_mass(k,4) for k in range(right,top))
    gap = J-Y-cut-top
    base = selected_mass(p0,q0)*gap//Y
    anchored = (selected_mass(p0,q0)*gap//955)*955//Y

    p1 = sum(reciprocal_mass(k,16) for k in range(4*left,4*cut))
    q1 = sum(reciprocal_mass(k,16) for k in range(4*right,4*top))
    lparts = [selected_mass(sum(reciprocal_mass(k,16) for k in range(4*left,16*p+d)),q1)
              *step//(4*Y) for d in range(step,16,step)]
    rparts = [selected_mass(p1,sum(reciprocal_mass(k,16) for k in range(4*right,16*q+d)))
              *step//(4*Y) for d in range(step,16,step)]
    return anchored,base,lparts,rparts


def endpoint(height):
    lo, hi = 0, 1 << (height//8+2)
    while lo < hi:
        m = (lo+hi)//2
        if (m*m+2*m)**4 < 1 << height:
            lo = m + 1
        else:
            hi = m
    return lo


def write_table(path, header, rows):
    with path.open('w') as stream:
        writer = csv.writer(stream,delimiter='\t',lineterminator='\n')
        writer.writerow(header)
        writer.writerows(rows)


def read_words(path):
    raw = path.read_bytes()
    return struct.unpack(f'{len(raw)//8}Q',raw)


def run(out, reprice, height=1949, step=None, replacement_count=None):
    preferred_step, preferred_count = PLANS[height]
    if step is None:
        step = preferred_step
    if replacement_count is None:
        replacement_count = preferred_count
    HEIGHT, Y, J = height, height - 1001, height + 1
    OFFSET = 2 * (1956 - height)
    candidates = None
    out.mkdir(parents=True,exist_ok=True)
    cxx = os.environ.get('CXX','c++')
    with TemporaryDirectory(prefix=f'oppermann-d9-{height}-replay-') as temporary:
        tmp = Path(temporary)
        markers, _ = replay(tmp, ARCHIVE, HEIGHT, cutoff=Y, max_level=832, local_root=True,
                            sieve_score=Z, level_radius=28, schoenfeld_tail=True)
        (out/'markers.tsv').write_text(markers)
        source = build_programs(tmp,ARCHIVE,('wheel_corners',))
        original = (source/'cofactors.cpp').read_text()
        for old, new in [('8*K>16*A0+392','8*(K+10792)>16*A0+392'),
                         ('8*s-16*A0','8*(s+10792)-16*A0')]:
            assert original.count(old) == 1
            original = original.replace(old,new)
        corrected = tmp/'cofactors.cpp'
        corrected.write_text(original)
        subprocess.run([cxx,'-std=c++20','-O3','-I',source,corrected,'-o',tmp/'cofactors'],check=True)
        lanes = read_words(write_lanes(tmp,MASTER,WIDTH,Z,Z))
        pairs = read_words(write_lanes(tmp,MASTER,WIDTH,Z,TOP))
        table = runpy.run_path(str(source/'terminal.py'))
        if reprice or replacement_count:
            binary = tmp/'dyadic_profile_pairs'
            subprocess.run([cxx,'-std=c++20','-O3','-fsanitize=signed-integer-overflow',
                            '-fno-sanitize-recover=signed-integer-overflow','-DOP_WEIGHTED_SUPPORT',
                            '-I',source,PROJECT/'dyadic_profile_pairs.cpp','-o',binary],check=True)
            candidates = subprocess.check_output([binary,'--reprice-existing'],
                                                  input=f'{HEIGHT} {Z} {Y}\n',text=True)
            (out/'reprice.tsv').write_text(candidates)

    H = S = cost = 0
    norm = fraction(309*Z,500)
    for line in markers.splitlines():
        kind, i, *values = line.split()
        i, values = int(i), list(map(int,values))
        if kind == 'cell':
            cost += product(norm,values[-1])
        else:
            H += values[-2]
            S += product(fraction(Y-max(Z,4*i),Y),cost+values[2]*product(norm,1))
            cost = 0
    rough = Q-lanes[WIDTH+OFFSET]
    gross = rough*(Q*(3*Y-J)//Y)//Q
    suffix = fine.fine_mark_bound(lanes,OFFSET,872,Y,Y,table['weighted'])
    debit = square_debit(HEIGHT,Z)
    coarse.WIDTH = fine.WIDTH = WIDTH
    coarse.TOP = fine.TOP = TOP
    cumulative = [0]*(Z+1)
    for q in range(Z+1,1000):
        cumulative.append(cumulative[-1]+lower_mass(q))
    cw = coarse.physical_refunds(pairs,cumulative,Z,OFFSET,J,Z,Y,ratio=RATIO)
    fw = fine.fine_physical_refunds(pairs,Z,OFFSET,J,Z,Y)
    boxes = [(p,p) for p in range(47,63)]+[(62,63)]
    physical = [(p,q,cw.get((p,q),0),fw.get((p,q),0),
                 max(cw.get((p,q),0),fw.get((p,q),0))) for p,q in boxes]
    write_table(out/'physical.tsv',('p','q','quarter','sixteenth','chosen'),physical)

    proposal_path = PROJECT/'data/first-d9-analytic-pairs.tsv'
    support_path = PROJECT/'data/first-d9-analytic-support.tsv'
    proposals = [tuple(map(int,l.split())) for l in proposal_path.read_text().splitlines()]
    source_profiles = [tuple(l.split()) for l in support_path.read_text().splitlines()]
    assert len(proposals)==len(source_profiles)==614
    original_rows = []
    for i, (r, profile) in enumerate(zip(proposals, source_profiles)):
        p, q, cut, gap, _, level, penalty, error, _, _ = r
        assert (p, q) == tuple(map(int, profile[:2]))
        support = [int(word.split(',')[1]) for word in profile[2:]]
        spatial_word = spatial(HEIGHT, p, q, level, support)
        anchor, base, left, right = price_parts(p, q, error, spatial_word, step, Y, J)
        original_rows.append((i, p, q, cut, gap, level, penalty, error, spatial_word, anchor,
                              base, *left, *right, base + sum(left) + sum(right)))

    selected = []
    pairs_out = original_rows.copy()
    if replacement_count:
        by_box = {(row[1], row[2]): row for row in original_rows}
        a, z, y, *proposals = candidates.split()
        assert (int(a), int(z), int(y)) == (HEIGHT, Z, Y)
        gains = []
        for proposal in proposals:
            metadata = proposal.split(':')
            p, q, _, cut, gap, _, level, penalty, error, spatial_word = map(int, metadata[:10])
            old = by_box.get((p, q))
            if old is None:
                continue
            i = old[0]
            assert (cut, gap) == (old[3], old[4])
            _, base, left, right = price_parts(p, q, error, spatial_word, step, Y, J)
            credit = base + sum(left) + sum(right)
            gain = credit - old[-1]
            if 0 < gain:
                support = [tuple(map(int, word.split(','))) for word in metadata[10:]]
                assert len(support) == 15
                row = (i, p, q, cut, gap, level, penalty, error, spatial_word, old[9],
                       base, *left, *right, credit)
                gains.append((gain, i, row, support))
        if len(gains) < replacement_count:
            raise ValueError('insufficient strictly profitable Rosser replacements')
        selected = sorted(gains, reverse=True)[:replacement_count]
        for _, i, row, _ in selected:
            pairs_out[i] = row
        write_table(out/'replacements.tsv',
                    ('index', 'p', 'q', 'level', 'penalty', 'error', 'spatial', 'net_gain',
                     *(f'support_{k}' for k in range(1, 16))),
                    [(i, row[1], row[2], *row[5:9], gain,
                      *(f'{kind},{word}' for kind, word in support))
                     for gain, i, row, support in selected])

    cuts = range(step, 16, step)
    write_table(out/'analytic-pairs.tsv',
                ('index', 'p', 'q', 'cut', 'gap', 'level', 'penalty', 'error', 'spatial', 'old_price',
                 'base', *(f'left_{d}' for d in cuts), *(f'right_{d}' for d in cuts), f'step{step}_price'),
                pairs_out)

    physical_total = sum(row[-1] for row in physical)
    old_analytic = sum(row[9] for row in original_rows)
    analytic = sum(row[-1] for row in pairs_out)
    base = sum(row[10] for row in pairs_out)
    split = 11 + len(cuts)
    left = sum(sum(row[11:split]) for row in pairs_out)
    right = sum(sum(row[split:-1]) for row in pairs_out)
    margin = gross - H - S - suffix - debit + physical_total + analytic
    exact_common = {
        1948: (8277465475138, 8316245174894, 80356100351, 203093415720, 8, 6893801767, 312573750108),
        1949: (8287329522948, 8322141008104, 79349029834, 208103129122, 8, 6903176569, 314213496194),
    }
    assert (gross, H, S, suffix, debit, physical_total, old_analytic) == exact_common[height]
    known_margins = {(1949, 4, 0): 507064321, (1948, 1, 47): 1773629, (1948, 1, 64): 214106563}
    expected_margin = known_margins.get((height, step, replacement_count))
    assert expected_margin is None or expected_margin == margin
    summary = dict(a=HEIGHT,J=J,Y=Y,Z=Z,offset=OFFSET,width=WIDTH,step=step,rough=rough,
                   lower=endpoint(HEIGHT),upper=endpoint(HEIGHT+1)-1,gross=gross,marked_harmonic=H,
                   marked_spatial=S,marked=H+S,suffix=suffix,debit=debit,physical=physical_total,
                   old_analytic=old_analytic,pair_base=base,left=left,right=right,analytic=analytic,
                   refund=physical_total+analytic,margin=margin)
    if selected:
        summary['replacements'] = len(selected)
        summary['replacement_gain'] = sum(gain for gain, _, _, _ in selected)
    summary['inputs_sha256'] = {f.name:hashlib.sha256(f.read_bytes()).hexdigest()
                               for f in (proposal_path,support_path,out/'markers.tsv')}
    (out/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(json.dumps(summary,indent=2))


def read_tsv(path):
    with path.open() as stream:
        return [dict((key,int(value)) for key,value in row.items())
                for row in csv.DictReader(stream,delimiter='\t')]


def generate_choices(data, output, height, *, cell=None, module=None, namespace=None, prefixes=None):
    cell = cell or f'Cell{height}'
    module = module or f'OppermannP2.Analytic.LowerD9Cells.{cell}'
    namespace = namespace or f'OppermannP2.AdaptiveD9BelowFamily.{cell}'
    output.mkdir(parents=True, exist_ok=True)
    with (data/'replacements.tsv').open() as stream:
        chosen = list(csv.DictReader(stream, delimiter='\t'))

    blocks = [chosen[i:i + 8] for i in range(0, len(chosen), 8)]
    for part, block in enumerate(blocks):
        lines = [
            'import OppermannP2.Analytic.AdaptiveD9BelowSliced', '',
            f'namespace {namespace}', '',
            'open AdaptiveD9BelowSliced (PairChoices ChoicesChecked)',
            'open AdaptivePairRepriced (Choice)', '',
            'set_option Elab.async false', 'set_option maxRecDepth 60000',
            'set_option maxHeartbeats 0', 'set_option exponentiation.threshold 10000', '',
        ]
        names = []
        labels = []
        for row in block:
            label = row['index']
            name = f'row{label}'
            names.append(name)
            labels.append(label)
            support = ', '.join(f"({row[f'support_{k}'].replace(',', ', ')})"
                                for k in range(1, 16))
            penalty = 'true' if row['penalty'] == '16' else 'false'
            word = ', '.join((row['p'], row['q'], row['level'], penalty, row['error'], row['spatial']))
            lines.extend((
                f'private def {name} : ℕ × Choice :=',
                f'  ({label}, ⟨{word},',
                f'    #[{support}]⟩)', '',
                f'private theorem ready{label} : AdaptivePairRepriced.Checked {height} {name}.2 ∧',
                f'    ({name}.2.p,{name}.2.q) = ((AdaptivePairCandidates.entry {name}.1).p,',
                f'      (AdaptivePairCandidates.entry {name}.1).q) :=',
                '  ⟨by decide +kernel,rfl⟩', '',
            ))
        lines += [f"def rows{part} : PairChoices := [{', '.join(names)}]", '',
                  f'theorem rows{part}_checked : ChoicesChecked {height} rows{part} := by',
                  '  intro row member',
                  f'  simp only [rows{part},List.mem_cons,List.mem_nil_iff,or_false] at member',
                  '  rcases member with ' + ' | '.join('rfl' for _ in block)]
        lines += [f'  · exact ready{label}' for label in labels]
        lines += ['', f'end {namespace}', '']
        (output/f'{cell}Choices{part}.lean').write_text('\n'.join(lines))

    if prefixes is None:
        prefixes = [(len(blocks), f'{cell}Choices', 'rows')]
    for number, name, rows_name in prefixes:
        lines = [f'import {module}Choices{i}' for i in range(number)]
        joined_rows = f'rows{number - 1}'
        joined_proof = f'rows{number - 1}_checked'
        for i in reversed(range(number - 1)):
            joined_rows = f'rows{i} ++ ({joined_rows})'
            joined_proof = f'append_checked rows{i}_checked ({joined_proof})'
        lines += ['', f'namespace {namespace}', '',
                  'open AdaptiveD9BelowSliced (PairChoices ChoicesChecked)', '']
        if number > 1:
            lines += [
                'private theorem append_checked {a : ℕ} {left right : PairChoices}',
                '    (hl : ChoicesChecked a left) (hr : ChoicesChecked a right) :',
                '    ChoicesChecked a (left ++ right) := by',
                '  intro row member',
                '  exact (List.mem_append.mp member).elim (hl row) (hr row)', '',
            ]
        lines += [f'def {rows_name} : PairChoices := {joined_rows}', '',
                  f'theorem {rows_name}_checked : ChoicesChecked {height} {rows_name} :=',
                  f'  {joined_proof}', '', f'end {namespace}', '']
        (output/f'{name}.lean').write_text('\n'.join(lines))


def generate_lean(data, output):
    summary=json.loads((data/'summary.json').read_text())
    physical=read_tsv(data/'physical.tsv')
    analytic=read_tsv(data/'analytic-pairs.tsv')
    a, y, step = (summary[key] for key in ('a', 'Y', 'step'))
    selected = summary.get('replacements', 0)
    if summary['margin'] <= 0:
        raise ValueError('the selected replay has no positive D9 margin')
    assert len(physical)==17 and len(analytic)==614
    price_column = f'step{step}_price'
    chunks=[(start,min(start+32,614),sum(row[price_column] for row in analytic[start:start+32]))
            for start in range(0,614,32)]
    assert sum(value for _,_,value in chunks)==summary['analytic']
    (data/'chunks32.tsv').write_text(f'start\tend\t{price_column}\n'+''.join(
        f'{start}\t{end}\t{value}\n' for start,end,value in chunks))
    output.mkdir(parents=True,exist_ok=True)
    cell = f'Cell{a}'
    namespace = f'OppermannP2.AdaptiveD9BelowFamily.{cell}'
    fee = f'feeWith rows {a} {y} {step}' if selected else f'fee {a} {y} {step}'
    if selected:
        generate_choices(data, output, a)
    parent = ('OppermannP2.Analytic.LowerD9Cells.' + cell + 'Choices' if selected
              else 'OppermannP2.Analytic.AdaptiveD9BelowSliced')
    for part in range(5):
        lines=[f'import {parent}',
               '', f'namespace {namespace}',
               '', 'open Finset AdaptiveD9BelowSliced',
               '', 'set_option Elab.async false','set_option maxRecDepth 60000',
               'set_option maxHeartbeats 0','set_option exponentiation.threshold 10000','']
        for start,end,value in chunks[4*part:4*(part+1)]:
            lines.append(f'theorem checked{start} : (∑ i ∈ Ico {start} {end}, {fee} i) = {value} := by')
            lines.extend(['  decide +kernel',''])
        lines.append(f'end {namespace}')
        (output/f'{cell}Pairs{part}.lean').write_text('\n'.join(lines)+'\n')

    template=(PROJECT/'OppermannP2/Analytic/LowerD9Cells/Cell1950.lean').read_text()
    text=template[:template.index('private theorem available')]
    text=text.replace('Cell1950',cell).replace('lower-d9-marked-1950.tsv',f'lower-d9-marked-{a}.tsv')
    fee_name = 'feeWith' if selected else 'fee'
    text=text.replace('open Finset LegendreP2', f'open Finset LegendreP2\nopen AdaptiveD9BelowSliced ({fee_name})')
    text='import OppermannP2.Analytic.AdaptiveD9HeightBand\n'+text
    substitutions={'1950':str(a),'1951':str(a+1),'949':str(y),'12':str(summary['offset']),
                   '8406365435503':str(summary['marked']),
                   '8327475100191':str(summary['marked_harmonic']),
                   '78890335312':str(summary['marked_spatial']),
                   '8297172684299':str(summary['gross']),
                   '213168407469':str(summary['suffix']),
                   '6912546826':str(summary['physical']),
                   '315699581269':str(summary['analytic'])}
    old_physical_words = re.findall(r'boxWordAt 12 1951 949 \d+ \d+ = (\d+) := rfl', template)
    if len(old_physical_words) != len(physical):
        raise ValueError('unexpected physical-box layout in Cell1950.lean')
    for old, fresh in zip(old_physical_words, physical):
        substitutions[old] = str(fresh['chosen'])
    pattern=re.compile(r'\b(?:'+'|'.join(re.escape(k) for k in sorted(substitutions,key=len,reverse=True))+r')\b')
    # The score in theorem names is already rewritten and remains independent of literals.
    text=text.replace('pairFee 1950 949', 'PAIR_FEE')
    text=pattern.sub(lambda m:substitutions[m.group(0)],text).replace('PAIR_FEE',fee)
    readout = 'RepricedReadouts' if selected else 'Readouts'
    proof = 'holdsAt_height_repriced' if selected else 'holdsAt_height'
    extra = '  rows := rows\n  rows_checked := rows_checked\n' if selected else ''
    text+=f'''theorem margin_eq :
    ({summary['gross']}:ℤ)-({summary['marked']}+{summary['suffix']}:ℕ)-
      SievePointwise.dyadicSquareDebit {a} 190 scale+{summary['refund']} = {summary['margin']} := by
  decide +kernel

noncomputable def readouts : AdaptiveD9BelowSliced.{readout} (read output) {a} {y} {step} where
{extra}  columns := data
  check := fun _ => column_by_chunks mark0 mark1 mark2 mark3 mark4 mark5 mark6
  marked := {summary['marked']}
  marked_eq := marked
  tail := {summary['suffix']}
  tail_eq := suffix_word
  initial := {summary['gross']}
  initial_eq := rough
  physical := {summary['physical']}
  physical_eq := physical_word
  price := {fee}
  price_eq := rfl
  refund := {summary['refund']}
  refund_eq := (congrArg (·+{summary['physical']}) pair_total).trans (by decide +kernel)
  positive := lt_of_lt_of_eq (by decide : (0:ℤ)<{summary['margin']}) margin_eq.symm

attribute [local irreducible] output readouts

theorem verified (theta : Theta4) (root : ThetaRoot) (strong : StrongTheta) {{n : ℕ}}
    (lo : 2^{a} ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^{a+1}) : HoldsAt n :=
  AdaptiveD9BelowSliced.{proof} theta root strong
    (by decide) (by decide) (by decide) (by decide) lo hi readouts

def lower : ℕ := {summary['lower']}
def upper : ℕ := {summary['upper']}

open AdaptiveD9HeightBand (height)

private theorem endpoints :
    height (lower-1) < 2^{a} ∧ 2^{a} ≤ height lower ∧
    height upper < 2^{a+1} ∧ 2^{a+1} ≤ height (upper+1) := by decide +kernel

theorem height_iff (n : ℕ) :
    (2^{a} ≤ (n^2+2*n)^4 ∧ (n^2+2*n)^4 < 2^{a+1}) ↔ lower ≤ n ∧ n ≤ upper :=
  AdaptiveD9HeightBand.height_iff endpoints n

#print axioms verified

end {namespace}
'''
    (output/f'{cell}.lean').write_text(text)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path,help='directory for the exact replayed integer words')
    parser.add_argument('--height',type=int,choices=PLANS,default=1949)
    parser.add_argument('--step',type=int,choices=(1,2,4,8,16),help='sixteenth-bit sample stride')
    parser.add_argument('--replacements',type=int,help='number of profitable Rosser replacements to use')
    parser.add_argument('--reprice',action='store_true',help='also emit the full Rosser-level search')
    parser.add_argument('--lean-output',type=Path,help='generate the Lean certificate sources here')
    args = parser.parse_args()
    if args.replacements is not None and args.replacements < 0:
        parser.error('--replacements must be nonnegative')
    run(args.output,args.reprice,args.height,args.step,args.replacements)
    if args.lean_output is not None:
        generate_lean(args.output,args.lean_output)
