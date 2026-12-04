#!/usr/bin/env python3
"""Price the common heads and width-shared tails of the 174-row checkpoint cover."""

import argparse
from collections import defaultdict
from dataclasses import asdict, dataclass
import json
from math import gcd
from pathlib import Path
import re
from struct import iter_unpack, pack, unpack_from

from check_quadratic_rebate800_fee_envelope import BRIDGE, DATA, HEAD, PROJECT, shared_heads, suffix_moments, tail_upper
from check_quadratic_rebate800_wide_rows import REUSE_PROFILE, fixed_intervals
from gen_joint_implicit_centered import centered_term, rounded_up
from gen_quadratic_compressed_tail_certificate import literal, panel_source
from gen_quadratic_head_chord_receipt import receipt as head_receipt


RECEIPTS = DATA / 'ordinary-two/wide-checkpoint128'
ANCHOR, LOW_SCORE, TAIL_SCORE = 33537, 1600, 8193
MODULE = 'HalfTerminalQuadraticRebate800CheckpointFee'
NAMESPACE = 'OppermannP2.HalfTerminalQuadratic.CheckpointFees'
OPTIONS = '''set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option exponentiation.threshold 1500000'''


def lean_array(values):
    return '#[' + ', '.join(map(str, values)) + ']'


def lean_write(module, text):
    path = PROJECT / 'OppermannP2' / f'{module}.lean'
    path.parent.mkdir(parents=True, exist_ok=True)
    if not path.exists() or path.read_text() != text:
        path.write_text(text)


@dataclass(frozen=True)
class Tail:
    width: int
    first: int
    last: int
    begin: int
    stop: int
    base: int
    data: list[int]


def read_inputs(source, expected=None):
    rows = [tuple(map(int, line.split())) for line in (source / 'rows.tsv').read_text().splitlines()]
    expected = list(fixed_intervals(REUSE_PROFILE)) if expected is None else expected
    if [row[:2] for row in rows] != expected:
        raise ValueError('unexpected reused-route score cover')
    if any(gross - square - mark != net for _, _, gross, square, mark, net in rows):
        raise ValueError('inconsistent row margins')
    head = (source / 'head-rows.bin').read_bytes()
    if len(head) != 8 * HEAD * len(rows):
        raise ValueError('incomplete unreduced head tape')
    tapes = [unpack_from(f'<{HEAD}Q', head, 8 * HEAD * i) for i in range(len(rows))]
    masses = [int.from_bytes(word, 'little') for word, in iter_unpack(
        '16s', (BRIDGE / 'head-chords/bank-masses.bin').read_bytes())]
    return rows, tapes, masses


def tails_and_prices(source, rows):
    lowers = defaultdict(list)
    for lo, hi, *_ in rows:
        lowers[hi - lo].append(lo)
    tail_prices, tails = {}, {}
    for width, group in sorted(lowers.items()):
        first, last = min(group), max(group)
        begin, stop = ANCHOR - last + TAIL_SCORE, ANCHOR + width - 400
        base = TAIL_SCORE - (last - first)
        raw = [word for word, in iter_unpack('<q', (source / f'tail-raw-{width}.bin').read_bytes())]
        raw = raw[begin - 10435:stop - 10435]
        if len(raw) != stop - begin or min(raw) < 0:
            raise ValueError(f'incomplete absolute tail data for width {width}')
        tails[width] = Tail(width, first, last, begin, stop, base, raw)
        moments = suffix_moments(raw, base)
        for lo in group:
            trim = lo + width - 400
            start = last - lo
            tail_prices[lo, lo + width] = (
                rounded_up(raw[start], trim), tail_upper(raw, moments, base, start, lo - first, trim))
    return tails, tail_prices


def price(source, reserve, expected=None):
    rows, tapes, masses = read_inputs(source, expected)
    tails, tail_prices = tails_and_prices(source, rows)
    initial, tail_price = zip(*(tail_prices[row[:2]] for row in rows), strict=True)
    caps = [gross - square - right - reserve for (_, _, gross, square, _, _), right in zip(rows, tail_price, strict=True)]
    groups = list(shared_heads(tapes, masses, caps, initial))
    records = []
    for p, (start, stop, tape, head_cost, _) in enumerate(groups):
        for i in range(start, stop):
            lo, hi, gross, square, _, _ = rows[i]
            bridge = centered_term(8192, tape[-1], initial[i])
            debit = head_cost + bridge + tail_price[i]
            records.append(dict(lo=lo, hi=hi, head=p, firstTail=initial[i], tail=tail_price[i], debit=debit,
                                margin=gross-square-debit))
    return groups, tails, records


def write_receipts(out, groups, tails, records):
    out.mkdir(parents=True, exist_ok=True)
    (out / 'head-tapes.bin').write_bytes(b''.join(pack(f'<{HEAD}Q', *group[2]) for group in groups))
    (out / 'panel-stops.tsv').write_text(''.join(f'{group[1]}\n' for group in groups))
    (out / 'debits.tsv').write_text(''.join(f"{r['lo']}\t{r['hi']}\t{r['debit']}\t{r['margin']}\n" for r in records))
    tail_metadata = [dict((k, v) for k, v in asdict(t).items() if k != 'data') for t in tails.values()]
    receipt = dict(heads=[dict(first=a, last=b, cost=cost, seam=tape[-1]) for a, b, tape, cost, _ in groups],
                   tails=tail_metadata, rows=records)
    (out / 'prices.json').write_text(json.dumps(receipt, indent=2)+'\n')


def prepare_heads(groups, records, masses):
    size, count = len(records), len(groups)
    indices = lean_array(r['head'] for r in records)
    prices = lean_array(g[3] for g in groups)
    seams = lean_array(g[2][-1] for g in groups)
    packed = '\n'.join(f'private def panelWords{i} : WordTree := checkpointHeadTape% {i}' for i in range(count))
    selectors = '\n'.join(f'  | {i} => panelWords{i}' for i in range(count))
    lean_write(f'{MODULE}Data', f'''import OppermannP2.HalfTerminalQuadraticRebate800FeeData
import OppermannP2.HalfTerminalQuadraticRebate800CheckpointBudget

/-! Fee and debit tapes of the shared 174-row checkpoint cover. -/

namespace {NAMESPACE}

open Rebate800FeeData
open Rebate800WideRows (checkpointRowAt)
open Lean Elab Term
open private treeExpr from OppermannP2.HalfTerminalQuadraticSharedMomentVerified

{OPTIONS}

elab "checkpointHeadTape% " panel:num : term => do
  let some source := (System.FilePath.mk (← getFileName)).parent | throwError "missing head tape source"
  let root := source / ".." / "data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase/ordinary-two/wide-checkpoint128"
  let bytes ← IO.FS.readBinFile (root / "head-tapes.bin")
  unless bytes.size = {8 * count * HEAD} && panel.getNat < {count} do
    throwError "invalid checkpoint head tape dimensions"
  let begin := {8 * HEAD}*panel.getNat
  let segment := bytes.extract begin (begin+{8 * HEAD})
  return treeExpr (segment ++ ByteArray.mk (Array.replicate {80 * ((HEAD + 9) // 10) - 8 * HEAD} 0)) 0 {(HEAD + 9) // 10}

{packed}

private def words : ℕ → WordTree
{selectors}
  | _ => panelWords0

def headTape (p k : ℕ) : ℕ := wordAt (words p) (k-1600)

private def headPanelAt (i : ℕ) : ℕ := ({indices} : Array ℕ)[i]!

def headPanel (i : Fin {size}) : ℕ := headPanelAt i.val

theorem headPanel_fit : ∀ i : Fin {size}, headPanel i < {count} := by decide +kernel

private theorem headPanel_step : ∀ i : Fin {size-1}, headPanelAt i.val ≤ headPanelAt (i.val+1) := by decide +kernel

theorem headPanel_mono : Monotone headPanel := by
  intro i j order
  change i.val ≤ j.val at order
  have increasing (last : ℕ) (order : i.val ≤ last) : last < {size} → headPanelAt i.val ≤ headPanelAt last := by
    induction last, order using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ last _ ih =>
      intro within
      exact (ih (by omega)).trans (headPanel_step ⟨last, by omega⟩)
  exact increasing j.val order j.isLt

def headFee (i : Fin {size}) (k : ℕ) : ℕ := headTape (headPanel i) k

def headCost (p : ℕ) : ℕ := ({prices} : Array ℕ)[p]!

def seam (p : ℕ) : ℕ := ({seams} : Array ℕ)[p]!

theorem headTape_seam : ∀ p : Fin {count}, headTape p.val 8192 = seam p.val := by decide +kernel

def debit (i : Fin {size}) : ℕ := (checkpointRowAt i).debit

end {NAMESPACE}
''')
    modules = []
    stride = 3
    for start in range(0, count, stride):
        module = f'{MODULE}HeadParts/Block{start // stride}'
        modules.append(module)
        text = []
        for j in range(start, min(start + stride, count)):
            receipt = '\n'.join(head_receipt(groups[j][2], masses, j))
            receipt = re.sub(r'\n  headCostCheck% \d+', '\n  by decide +kernel', receipt)
            text.append(receipt.replace('tape ', 'headTape ').replace(f'#print axioms cost{j}\n', ''))
        pieces = '\n'.join(text)
        lean_write(module, f'''import OppermannP2.{MODULE}Data

namespace {NAMESPACE}

open Rebate800FeeData
open CompressedTail (costWindow joinCost middleCharge centeredCharge headPrefix headPrefix_of_replay)

{OPTIONS}

{pieces}

end {NAMESPACE}
''')
    imports = '\n'.join('import OppermannP2.' + mod.replace('/', '.') for mod in modules)
    cases = '\n'.join(f'  · exact cost{j}' for j in range(count))
    lean_write(f'{MODULE}Head', f'''{imports}

namespace {NAMESPACE}

open CompressedTail (headPrefix)

{OPTIONS}
attribute [local irreducible] headPrefix headTape

theorem head_cost (i : Fin {count}) : headPrefix (headTape i.val) = headCost i.val := by
  fin_cases i
{cases}

#print axioms head_cost

end {NAMESPACE}
''')


def prepare_tail(tail, lowers):
    width, first, last, base, raw = tail.width, tail.first, tail.last, tail.base, tail.data
    stride = gcd(width, *(last - lo for lo in lowers))
    cut, length = 10000 - base, len(raw)
    positions = range(0, last - first + 1, stride)
    count = len(positions)
    moments = suffix_moments(raw, base)
    prices = lean_array(tail_upper(raw, moments, base, start, last - first - start, last - start + width - 400)
                        for start in positions)
    words = ',\n'.join(f'  {literal(tuple(a-b for a,b in zip(moments[start], moments[cut], strict=True)))}'
                        for start in positions)
    panels = '\n'.join(panel_source(raw + [0], 'right', cut, length, base))
    lean_write(f'{MODULE}TailParts/Width{width}', f'''import OppermannP2.{MODULE}Core

namespace {NAMESPACE}.Tail{width}

open Finset

{OPTIONS}

def band : TailBand := ⟨{width}, {first}, {last}, {stride}⟩
def count : ℕ := {count}
def price (i : ℕ) : ℕ := ({prices} : Array ℕ)[i]!
private def raw : ℕ → ℕ := band.roof

private def leftWords : List SharedMoments := [
{words}
]

private theorem checked : SharedMoments.checkSuffixes {base} {cut} {stride} raw 0 leftWords = true := by decide +kernel

private theorem leftWords_length : leftWords.length = count := by decide +kernel

private def record (i : Fin count) : SharedMoments :=
  leftWords[i.val]'(by simpa only [leftWords_length] using i.isLt)

private theorem leftChecked (i : Fin count) :
    SharedMoments.sumFromAt band.base band.roof (band.start i.val) (band.splitAt-band.start i.val) = record i := by
  have found : leftWords[i.val]? = some (record i) := by
    rw [List.getElem?_eq_getElem (by simpa only [leftWords_length] using i.isLt)]
    rfl
  simpa only [raw, band, TailBand.base, TailBand.splitAt, TailBand.start, Nat.zero_add, Nat.mul_comm]
    using SharedMoments.checkSuffixes_sound checked found

{panels}

private theorem room : ∀ i : Fin count, band.meets i.val ∧ band.panelCap i.val (record i) rightWords ≤ price i.val := by
  unfold TailBand.meets
  decide +kernel

theorem tail_cost (i : Fin count) :
    (∑ j∈range (band.trimmed i.val-8193), centeredFee (8193+j)
      (routedFee (band.lower i.val) (band.upper i.val) (8193+j))
      (routedFee (band.lower i.val) (band.upper i.val) (8193+j+1))) ≤ price i.val :=
  band.centered_le (room i).1 (leftChecked i) rightChecked (room i).2

end {NAMESPACE}.Tail{width}
''')
    return stride


def prepare_tails(tails, records):
    widths = list(tails)
    lowers = defaultdict(list)
    for r in records:
        lowers[r['hi']-r['lo']].append(r['lo'])
    strides = {w: prepare_tail(tails[w], lowers[w]) for w in widths}
    imports = '\n'.join(f'import OppermannP2.{MODULE}TailParts.Width{width}' for width in widths)
    bands = lean_array(f'Tail{width}.band' for width in widths)
    counts = lean_array(f'Tail{width}.count' for width in widths)
    prices = lean_array(f'Tail{width}.price' for width in widths)
    band_indexes = lean_array(widths.index(r['hi'] - r['lo']) for r in records)
    positions = lean_array((tails[r['hi'] - r['lo']].last - r['lo']) // strides[r['hi'] - r['lo']] for r in records)
    cases = '\n'.join(f'  · exact Tail{width}.tail_cost ⟨i, fits⟩' for width in widths)
    lean_write(f'{MODULE}Tail', f'''{imports}

namespace {NAMESPACE}

open Finset
open Rebate800WideRows (checkpointRowAt)

{OPTIONS}

private def band (g : Fin {len(widths)}) : TailBand := {bands}[g.val]!
private def count (g : Fin {len(widths)}) : ℕ := {counts}[g.val]!
private def price (g : Fin {len(widths)}) : ℕ → ℕ := {prices}[g.val]!

def tailCharge (lo hi : ℕ) : ℕ :=
  ∑ j∈range (hi-400-8193), centeredFee (8193+j)
    (routedFee lo hi (8193+j)) (routedFee lo hi (8193+j+1))

private theorem tail_cost (g : Fin {len(widths)}) (i : ℕ) (fits : i < count g) :
    tailCharge ((band g).lower i) ((band g).upper i) ≤ price g i := by
  unfold tailCharge
  fin_cases g
{cases}

private def byWidth (i : Fin {len(records)}) : ℕ := ({band_indexes} : Array ℕ)[i.val]!
private def localIndex (i : Fin {len(records)}) : ℕ := ({positions} : Array ℕ)[i.val]!
private theorem byWidth_fit : ∀ i, byWidth i < {len(widths)} := by decide +kernel
private def widthOf (i : Fin {len(records)}) : Fin {len(widths)} := ⟨byWidth i, byWidth_fit i⟩

private theorem row_matches : ∀ i : Fin {len(records)},
    localIndex i < count (widthOf i) ∧
    (band (widthOf i)).lower (localIndex i) = (checkpointRowAt i).lo ∧
    (band (widthOf i)).upper (localIndex i) = (checkpointRowAt i).hi := by decide +kernel

def tailDebit (i : Fin {len(records)}) : ℕ := price (widthOf i) (localIndex i)

attribute [local irreducible] tailCharge checkpointRowAt band widthOf localIndex price

theorem row_tail_cost (i : Fin {len(records)}) :
    tailCharge (checkpointRowAt i).lo (checkpointRowAt i).hi ≤ tailDebit i := by
  obtain ⟨fits, lower, upper⟩ := row_matches i
  have cost := tail_cost (widthOf i) (localIndex i) fits
  rw [lower, upper] at cost
  unfold tailDebit
  exact cost

#print axioms row_tail_cost

end {NAMESPACE}
''')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path, help='directory exported by the wide-row proof runner')
    parser.add_argument('--output', type=Path, default=RECEIPTS)
    parser.add_argument('--reserve', type=int, default=1000)
    parser.add_argument('--lean', action='store_true', help='emit the Lean receipts against the retained tapes')
    args = parser.parse_args()
    if args.reserve < 1:
        parser.error('the shared certificate needs a positive reserve')
    groups, tails, records = price(args.source, args.reserve)
    write_receipts(args.output, groups, tails, records)
    if args.lean:
        if args.output.resolve() != RECEIPTS.resolve():
            parser.error('Lean receipts require the archive output directory')
        _, _, masses = read_inputs(args.source)
        prepare_heads(groups, records, masses)
        prepare_tails(tails, records)
    worst = min(records, key=lambda row: row['margin'])
    print(f"{len(records)} rows, {len(groups)} common heads, {len(tails)} width tapes. "
          f"Minimum margin {worst['margin']} on [{worst['lo']}, {worst['hi']}].")


if __name__ == '__main__':
    main()
