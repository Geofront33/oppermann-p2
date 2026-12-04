"""Replay D9 cells using prefixes of one ranked set of replacement orders."""

import argparse
from dataclasses import dataclass, replace
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
from tempfile import TemporaryDirectory

import check_dyadic_fine as fine
from check_d9_lower_sliced import (
    PROJECT, WIDTH, MASTER, TOP, Z, endpoint, generate_choices, price_parts,
    read_tsv, read_words, reciprocal_mass, spatial, write_table,
)
from check_d9_repriced_columns import replay as replay_markers
from check_dyadic_band import ARCHIVE, build_programs, write_lanes
from check_dyadic_coarse import WIDTH as WIDE
from check_dyadic_profile import square_debit
from check_second_d9_weighted_cells import Q, fraction, product


PLANS = {
    1976: (968, 32, 60405857),
    1977: (969, 64, 81249413),
    1978: (969, 96, 149937774),
    1979: (970, 128, 227624193),
    1980: (970, 160, 284433650),
    1981: (971, 192, 318933952),
    1982: (971, 224, 377475904),
}
ANCHOR = min(PLANS)


@dataclass(frozen=True)
class PairRow:
    index: int
    p: int
    q: int
    level: int
    penalty: int
    error: int
    word: int
    profile: tuple

    def retime(self, height):
        spatial_word = spatial(height, self.p, self.q, self.level, [word for _, word in self.profile])
        return replace(self, word=spatial_word)

    def refund(self, height, cutoff):
        _, base, left, right = price_parts(self.p, self.q, self.error, self.word, 1, cutoff, height + 1)
        return base, sum(left), sum(right)


def read_rows():
    proposals = (PROJECT/'data/first-d9-analytic-pairs.tsv').read_text().splitlines()
    profiles = (PROJECT/'data/first-d9-analytic-support.tsv').read_text().splitlines()
    assert len(proposals) == len(profiles) == 614
    result = []
    for i, (proposal, raw) in enumerate(zip(proposals, profiles)):
        p, q, _, _, _, level, penalty, error, word, _ = map(int, proposal.split())
        lo, hi, *support = raw.split()
        assert (p, q) == (int(lo), int(hi))
        result.append(PairRow(i, p, q, level, penalty, error, word,
                              tuple(tuple(map(int, entry.split(','))) for entry in support)))
    return result


def replacement_rows(work, archive_source, original):
    cxx = os.environ.get('CXX', 'c++')
    command = work/'dyadic_profile_pairs'
    subprocess.run([cxx, '-std=c++20', '-O3', '-DOP_WEIGHTED_SUPPORT',
                    '-fsanitize=signed-integer-overflow', '-fno-sanitize-recover=signed-integer-overflow',
                    '-I', archive_source, PROJECT/'dyadic_profile_pairs.cpp', '-o', command], check=True)
    cutoff = PLANS[ANCHOR][0]
    raw = subprocess.check_output([command, '--reprice-existing'],
                                  input=f'{ANCHOR} {Z} {cutoff}\n', text=True)
    a, z, y, *proposals = raw.split()
    assert (int(a), int(z), int(y)) == (ANCHOR, Z, cutoff)
    by_pair = {(row.p, row.q): row for row in original}
    gains = []
    for proposal in proposals:
        details = proposal.split(':')
        p, q, _, _, _, _, level, penalty, error, word = map(int, details[:10])
        old = by_pair.get((p, q))
        if old is None:
            continue
        profile = tuple(tuple(map(int, entry.split(','))) for entry in details[10:])
        row = PairRow(old.index, p, q, level, penalty, error, word, profile)
        gain = sum(row.refund(ANCHOR, cutoff)) - sum(old.retime(ANCHOR).refund(ANCHOR, cutoff))
        if 0 < gain:
            gains.append((gain, row))
    gains.sort(key=lambda pair: (pair[0], pair[1].index), reverse=True)
    maximum = max(count for _, count, _ in PLANS.values())
    assert maximum <= len(gains)
    return gains[:maximum]


def build_lanes(work, source):
    wide = read_words(write_lanes(work, MASTER, WIDE, Z, Z))
    original = (source/'cofactors.cpp').read_text()
    for old, new in (
        ('8*K>16*A0+392', '8*(K+10792)>16*A0+392'),
        ('8*s-16*A0', '8*(s+10792)-16*A0'),
    ):
        assert original.count(old) == 1
        original = original.replace(old, new)
    corrected = work/'narrow_cofactors.cpp'
    corrected.write_text(original)
    subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++20', '-O3',
                    '-I', source, corrected, '-o', work/'cofactors'], check=True)
    pairs = read_words(write_lanes(work, MASTER, WIDTH, Z, TOP))
    return wide, pairs


def marker_totals(markers, cutoff):
    harmonic = spatial_word = pending = 0
    norm = fraction(309*Z, 500)
    for line in markers.splitlines():
        tag, raw, *words = line.split()
        i = int(raw)
        words = list(map(int, words))
        if tag == 'cell':
            pending += product(norm, words[-1])
        else:
            harmonic += words[-2]
            weight = fraction(cutoff-max(Z, 4*i), cutoff)
            spatial_word += product(weight, pending+words[2]*product(norm, 1))
            pending = 0
    return harmonic, spatial_word


def physical_rows(words, height, cutoff):
    fine.WIDTH, fine.TOP = WIDTH, TOP
    old_lower = fine.fine_lower_mass
    try:
        fine.fine_lower_mass = lambda s: reciprocal_mass(s-1, 16)
        fees = fine.fine_physical_refunds(words, Z, -2*(height-1956), height+1, Z, cutoff)
    finally:
        fine.fine_lower_mass = old_lower
    boxes = [(p, p) for p in range(47, 63)]+[(62, q) for q in range(63, 66)]
    return [(p, q, fees.get((p, q), 0)) for p, q in boxes]


def replay(output, heights):
    output.mkdir(parents=True, exist_ok=True)
    originals = read_rows()
    with TemporaryDirectory(prefix='oppermann-d9-retimed-') as temp:
        work = Path(temp)
        source = build_programs(work, ARCHIVE, ('wheel_corners', 'cofactors'))
        ranked = replacement_rows(work, source, originals)
        wide, physical = build_lanes(work, source)
        rough = Q-physical[WIDTH]
        assert rough == 8788309542489
        weighted = runpy.run_path(str(source/'terminal.py'))['weighted']
        write_table(output/'replacements.tsv',
                    ('index', 'p', 'q', 'level', 'penalty', 'error', 'spatial', 'net_gain',
                     *(f'support_{k}' for k in range(1, 16))),
                    [(row.index, row.p, row.q, row.level, row.penalty, row.error, row.word, gain,
                      *(f'{kind},{word}' for kind, word in row.profile)) for gain, row in ranked])
        for a in heights:
            y, count, expected = PLANS[a]
            home = output/str(a)
            home.mkdir(exist_ok=True)
            run = work/str(a)
            run.mkdir()
            markers, _ = replay_markers(run, ARCHIVE, a, cutoff=y, max_level=832, local_root=True,
                                        sieve_score=Z, level_radius=40, schoenfeld_tail=True)
            (home/'markers.tsv').write_text(markers)
            harmonic, marked_spatial = marker_totals(markers, y)
            gross = rough*(Q*(3*y-a-1)//y)//Q
            suffix = fine.fine_mark_bound(wide, 2*(MASTER-a)+16, 872, y, y, weighted)
            debit = square_debit(a, Z)
            boxes = physical_rows(physical, a, y)
            write_table(home/'physical.tsv', ('p', 'q', 'credit'), boxes)

            chosen = {row.index: row for _, row in ranked[:count]}
            checks = []
            gain = 0
            for original in originals:
                current = chosen.get(original.index, original).retime(a)
                base, left, right = current.refund(a, y)
                checks.append((current.index, current.p, current.q, current.level, current.word,
                               base, left, right, base+left+right))
                if original.index in chosen:
                    gain += base+left+right-sum(original.retime(a).refund(a, y))
            write_table(home/'pairs.tsv', ('index', 'p', 'q', 'level', 'spatial', 'base', 'left', 'right', 'price'),
                        checks)
            analytic = sum(row[-1] for row in checks)
            physical_fee = sum(word for _, _, word in boxes)
            refund = analytic+physical_fee
            margin = gross-harmonic-marked_spatial-suffix-debit+refund
            assert margin == expected, (a, margin, expected)
            summary = dict(a=a, J=a+1, Y=y, Z=Z, k=a-1956, count=count, step=1,
                           lower=endpoint(a), upper=endpoint(a+1)-1, gross=gross, harmonic=harmonic,
                           spatial=marked_spatial, marked=harmonic+marked_spatial, suffix=suffix,
                           debit=debit, physical=physical_fee, analytic=analytic,
                           replacement_gain=gain, refund=refund, margin=margin,
                           markers_sha256=hashlib.sha256(markers.encode()).hexdigest())
            (home/'summary.json').write_text(json.dumps(summary, indent=2)+'\n')
            print(a, y, count, margin, flush=True)


NAMESPACE = 'OppermannP2.AdaptiveD9UpperCells'
MODULES = 'OppermannP2.Analytic.UpperD9Cells'
SETTINGS = """set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
"""


def generate_physical(data, output, summary):
    a, j, y, k, total = (summary[key] for key in ('a', 'J', 'Y', 'k', 'physical'))
    template = (PROJECT/'OppermannP2/Analytic/AdaptiveD9Physical1975.lean').read_text()
    physical = read_tsv(data/'physical.tsv')
    names = re.findall(r'= (\d+) := rfl', template)
    assert len(names) == len(physical) == 19
    values = {word: str(row['credit']) for word, row in zip(names, physical)}
    values['7350988645'] = str(sum(row['credit'] for row in physical[:17]))
    values['7361395118'] = str(total)
    pattern = re.compile(r'\b(?:'+'|'.join(map(re.escape, sorted(values, key=len, reverse=True)))+r')\b')
    text = pattern.sub(lambda m: values[m.group(0)], template)
    text = text.replace('OppermannP2.AdaptiveD9Physical1975', f'{NAMESPACE}.Cell{a}')
    text = text.replace('boxWord 19 1976 968', f'boxWord {k} {j} {y}')
    text = text.replace('word 19 1976 968', f'word {k} {j} {y}')
    (output/f'Cell{a}Physical.lean').write_text(text)


def generate_height(data, output, summary):
    a, j, y, k, count = (summary[key] for key in ('a', 'J', 'Y', 'k', 'count'))
    cell = f'Cell{a}'
    module = f'{MODULES}.{cell}'
    name = f'{NAMESPACE}.{cell}'
    (output/f'upper-d9-marked-{a}.tsv').write_bytes((data/'markers.tsv').read_bytes())
    generate_physical(data, output, summary)
    (output/f'{cell}Price.lean').write_text(f"""import {MODULES}.Retimed1976Prefix{count}

namespace {name}

def fee : ℕ → ℕ := AdaptivePairRetimed.priceWith rows{count} {a} {j} {y} 1

end {name}
""")

    fees = [row['price'] for row in read_tsv(data/'pairs.tsv')]
    assert len(fees) == 614
    assert sum(fees) == summary['analytic']
    bounds = [(s, min(s+32, 614)) for s in range(0, 614, 32)]
    for part in range(5):
        text = f"import {module}Price\n\nnamespace {name}\n\nopen Finset\n\n{SETTINGS}\n"
        for lo, hi in bounds[4*part:4*(part+1)]:
            text += f'theorem checked{lo} : (∑ i ∈ Ico {lo} {hi}, fee i) = {sum(fees[lo:hi])} := by\n  decide +kernel\n\n'
        (output/f'{cell}Pairs{part}.lean').write_text(text+f'end {name}\n')

    text = ''.join(f'import {module}Pairs{p}\n' for p in range(5))
    text += f"""import {module}Physical
import OppermannP2.Analytic.AdaptiveD9AboveRetimed
import OppermannP2.Analytic.AdaptiveD9CheckedChunks
import OppermannP2.Analytic.AdaptiveD9HeightBand
import OppermannP2.Analytic.AdaptivePairFreshRefundPrice

namespace {name}

open Finset
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open AdaptiveD9SharpMass (StrongTheta)
open AdaptiveD9AboveRetimed (Readouts analytic)
open AdaptiveD9RepricedColumns (Checked checked_by_chunks)
open AdaptiveD9ShiftedPhysical (grossWord)
open AdaptiveD9GeneralShiftedPhysical (suffixWord)
open HalfTable (scale)

{SETTINGS}
def data : Array WeightedFirstMarkedData.Column :=
  secondWeightedMarkedData% "data/upper-d9-marked-{a}.tsv"

"""
    for part, start in enumerate(range(47, 218, 25)):
        count_in_part = min(start+25, 218)-start
        text += f'private theorem mark{part} : ∀ t : Fin {count_in_part}, Checked {a} {y} data ({start}+t.val) := by\n  decide +kernel\n\n'

    text += f"""private theorem marked_total : (∑ i ∈ Ico 47 218, analytic {y} data i) = {summary['marked']} := by
  have harmonic : (∑ i ∈ Ico 47 218, AdaptiveD9SharpColumns.harmonic {y} data i) = {summary['harmonic']} := by
    decide +kernel
  have spatial : (∑ i ∈ Ico 47 218, AdaptiveD9SharpSpatial.computedRefined {y} data i) = {summary['spatial']} := by
    decide +kernel
  unfold analytic
  rw [sum_add_distrib,harmonic,spatial]

private theorem tail_total : suffixWord {k} {y} = {summary['suffix']} := by
  decide +kernel

private theorem pair_total : (∑ i ∈ range 614, fee i) = {summary['analytic']} := by
  rw [← Nat.Ico_zero_eq_range]
"""
    previous = 'checked0'
    for lo, hi in bounds[1:]:
        current = f'joined{hi}'
        text += f'  have {current} := AdaptivePairFreshRefundPrice.join fee\n'
        text += f'    (by decide : 0 ≤ {lo}) (by decide : {lo} ≤ {hi}) {previous} checked{lo}\n'
        previous = current
    text += f'  exact {previous}\n\n'
    text += f"""theorem margin_eq : (grossWord {k} {y}:ℤ) - ({summary['marked']}+{summary['suffix']}:ℕ) -
    SievePointwise.dyadicSquareDebit {a} 190 scale + {summary['refund']} = {summary['margin']} := by
  decide +kernel

noncomputable def readouts : Readouts {k} {y} where
  columns := data
  checked := fun _ => checked_by_chunks mark0 mark1 mark2 mark3 mark4 mark5 mark6
  marked := {summary['marked']}
  marked_eq := marked_total
  tail := {summary['suffix']}
  tail_eq := tail_total
  rows := rows{count}
  rows_checked := rows{count}_checked
  physical := {summary['physical']}
  physical_eq := readout
  fee := fee
  fee_eq := rfl
  refund := {summary['refund']}
  refund_eq := (congrArg (·+{summary['physical']}) pair_total).trans (by decide +kernel)
  positive := lt_of_lt_of_eq (by decide : (0:ℤ)<{summary['margin']}) margin_eq.symm

attribute [local irreducible] readouts

theorem verified (theta : Theta4) (root : ThetaRoot) (strong : StrongTheta) {{n : ℕ}}
    (lo : 2^{a} ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^{j}) : HoldsAt n :=
  AdaptiveD9AboveRetimed.holdsAt_height theta root strong
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    lo hi readouts

def lower : ℕ := {summary['lower']}
def upper : ℕ := {summary['upper']}

open AdaptiveD9HeightBand (height)

private theorem endpoints :
    height (lower-1) < 2^{a} ∧ 2^{a} ≤ height lower ∧
    height upper < 2^{j} ∧ 2^{j} ≤ height (upper+1) := by decide +kernel

theorem height_iff (n : ℕ) :
    (2^{a} ≤ (n^2+2*n)^4 ∧ (n^2+2*n)^4 < 2^{j}) ↔ lower ≤ n ∧ n ≤ upper :=
  AdaptiveD9HeightBand.height_iff endpoints n

#print axioms verified

end {name}
"""
    (output/f'{cell}.lean').write_text(text)


def generate_band(output):
    name = f'{NAMESPACE}.Retimed1976Through1979'
    text = ''.join(f'import {MODULES}.Cell{a}\n' for a in PLANS)
    text += f"""
namespace {name}

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open AdaptiveD9SharpMass (StrongTheta)

set_option exponentiation.threshold 10000

theorem prefix32 : rows128.take 32 = rows32 := rfl
theorem prefix64 : rows128.take 64 = rows64 := rfl
theorem prefix96 : rows128.take 96 = rows96 := rfl

theorem step1976 : Cell1976.upper + 1 = Cell1977.lower := by decide +kernel
theorem step1977 : Cell1977.upper + 1 = Cell1978.lower := by decide +kernel
theorem step1978 : Cell1978.upper + 1 = Cell1979.lower := by decide +kernel

theorem holdsAt_height (theta : Theta4) (root : ThetaRoot) (strong : StrongTheta) {{n : ℕ}}
    (lo : 2^1976 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^1980) : HoldsAt n := by
  by_cases first : (n^2+2*n)^4 < 2^1977
  · exact Cell1976.verified theta root strong lo first
  by_cases second : (n^2+2*n)^4 < 2^1978
  · exact Cell1977.verified theta root strong (le_of_not_gt first) second
  by_cases third : (n^2+2*n)^4 < 2^1979
  · exact Cell1978.verified theta root strong (le_of_not_gt second) third
  exact Cell1979.verified theta root strong (le_of_not_gt third) hi

#print axioms holdsAt_height

end {name}
"""
    (output/'Retimed1976Through1979.lean').write_text(text)


def generate_extension(output):
    name = f'{NAMESPACE}.Retimed1980Through1981'
    prefixes = ''
    for count in (128, 160):
        suffix = 'rows23'
        for i in reversed(range(count//8, 23)):
            suffix = f'rows{i} ++ ({suffix})'
        prefixes += f"""theorem prefix{count} : rows192.take {count} = rows{count} := by
  have layout : rows192 = rows{count} ++ ({suffix}) := by
    simp only [rows192, rows{count}, List.append_assoc]
  rw [layout]
  exact List.take_left' (by decide +kernel : rows{count}.length = {count})

"""
    text = f"""import {MODULES}.Cell1980
import {MODULES}.Cell1981
import {MODULES}.Retimed1976Prefix128

namespace {name}

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open AdaptiveD9SharpMass (StrongTheta)

set_option exponentiation.threshold 10000
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

{prefixes}theorem step1980 : Cell1980.upper + 1 = Cell1981.lower := by decide +kernel

theorem holdsAt_height (theta : Theta4) (root : ThetaRoot) (strong : StrongTheta) {{n : ℕ}}
    (lo : 2^1980 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^1982) : HoldsAt n := by
  by_cases first : (n^2+2*n)^4 < 2^1981
  · exact Cell1980.verified theta root strong lo first
  exact Cell1981.verified theta root strong (le_of_not_gt first) hi

#print axioms holdsAt_height

end {name}
"""
    (output/'Retimed1980Through1981.lean').write_text(text)


def generate_lean(data, output, heights):
    prefix_counts = sorted({count for _, count, _ in PLANS.values()})
    generate_choices(data, output, ANCHOR, cell='Retimed1976', module=f'{MODULES}.Retimed1976',
                     namespace=NAMESPACE, prefixes=[(n//8, f'Retimed1976Prefix{n}', f'rows{n}')
                                                    for n in prefix_counts])
    for a in heights:
        path = data/str(a)
        generate_height(path, output, json.loads((path/'summary.json').read_text()))
    if set(range(1976, 1980)) <= set(heights):
        generate_band(output)
    if {1980, 1981} <= set(heights):
        generate_extension(output)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--height', choices=PLANS, type=int, nargs='+', default=list(PLANS))
    parser.add_argument('--lean-output', type=Path)
    args = parser.parse_args()
    replay(args.output, args.height)
    if args.lean_output is not None:
        generate_lean(args.output, args.lean_output, args.height)
