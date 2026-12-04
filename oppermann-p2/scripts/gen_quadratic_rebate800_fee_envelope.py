#!/usr/bin/env python3
"""Generate the shared rebate-800 fee certificates."""

import json
from struct import iter_unpack

from check_quadratic_rebate800_fee_envelope import BRIDGE, DATA, HEAD, PROJECT
from gen_quadratic_compressed_tail_certificate import literal, panel_source, receipt
from gen_quadratic_head_chord_receipt import receipt as head_receipt

PREFIX = 'HalfTerminalQuadraticRebate800Fee'
NS = 'OppermannP2.HalfTerminalQuadratic.Rebate800FeeData'


def write(module, source):
    path = PROJECT / 'OppermannP2' / f'{module}.lean'
    path.parent.mkdir(parents=True, exist_ok=True)
    if not path.exists() or path.read_text() != source:
        path.write_text(source)


def checked_blocks(rows, condition, theorem):
    if rows % 32:
        raise ValueError('the row count is not a multiple of the receipt block size')
    count = rows // 32
    blocks = '\n'.join(f'''private theorem {theorem}Part{g} : Block {g} := by
  unfold Block
  decide +kernel
''' for g in range(count))
    cases = '\n'.join(f'  · exact {theorem}Part{g}' for g in range(count))
    return f'''private def Block (g : Fin {count}) : Prop :=
  ∀ j : Fin 32, {condition} ⟨32*g.val+j.val,by omega⟩

{blocks}
private theorem checkedBlock (g : Fin {count}) : Block g := by
  fin_cases g
{cases}

private theorem {theorem} (i : Fin {rows}) : {condition} i := by
  have inside := i.isLt
  let g : Fin {count} := ⟨i.val/32,by omega⟩
  let j : Fin 32 := ⟨i.val%32,Nat.mod_lt _ (by decide)⟩
  have same : (⟨32*g.val+j.val,by omega⟩ : Fin {rows})=i := Fin.ext (Nat.div_add_mod i.val 32)
  simpa only [same] using checkedBlock g j
'''


def tail_source(width, first, last, prices, name):
    rows = (last - first) // width
    spread = (rows - 1) * width
    trim = last - 400
    base = 8193 - spread
    cut = 10000 - base
    size = trim - 8193
    tail = size - cut
    raw = [word for word, _ in iter_unpack('<QI', (DATA / f'tail-{width}.bin').read_bytes())] + [0]
    if len(raw) != size + 1 or len(prices) != rows:
        raise ValueError(f'incorrect dimensions for the width-{width} tail')
    checks = ',\n'.join(f'  {literal(receipt(raw, width*j, cut, base))}' for j in range(rows))
    right = '\n'.join(panel_source(raw, 'right', cut, size, base))
    amounts = ','.join(map(str, prices[::-1]))
    caps = checked_blocks(rows, 'CapOK', 'cap_checked')
    return f'''import OppermannP2.{PREFIX}Data

namespace {NS}.{name}

open Finset LegendreP2.Elementary
open CompressedTail (twoPanelTailCap centered_tail_le_of_panels)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

private def tape : WordTree := rebate800FeeTape% "tail-{width}.bin", {size}, 12
def raw (j : ℕ) : ℕ := if j<{size} then wordAt tape j else 0
def price (i : Fin {rows}) : ℕ := (#[{amounts}] : Array ℕ)[i.val]!
private def records : List SharedMoments := [
{checks}
]

private theorem length_eq : records.length={rows} := by decide +kernel
private def record (i : Fin {rows}) : SharedMoments :=
  records[i.val]'(by simpa only [length_eq] using i.isLt)

private theorem checked : SharedMoments.checkSuffixes {base} {cut} {width} raw 0 records=true := by decide +kernel

private theorem leftAt (i : Fin {rows}) :
    SharedMoments.sumFromAt {base} raw ({width}*i.val) ({cut}-{width}*i.val)=record i := by
  have inside : i.val<records.length := by simpa only [length_eq] using i.isLt
  have found : records[i.val]?=some (record i) := by rw [List.getElem?_eq_getElem inside]; rfl
  simpa only [Nat.zero_add,Nat.mul_comm i.val {width}] using SharedMoments.checkSuffixes_sound checked found

{right}

private def CapOK (i : Fin {rows}) : Prop :=
    twoPanelTailCap (raw ({width}*i.val)) ({base}+{width}*i.val) ({cut}-{width}*i.val) {tail}
      ({spread}-{width}*i.val) ({trim}-{width}*i.val) 21100500 (record i) rightWords ≤ price i

private instance (i : Fin {rows}) : Decidable (CapOK i) := by unfold CapOK; infer_instance

{caps}

theorem tail_cost (i : Fin {rows}) :
    (∑ j∈range ({size}-{width}*i.val), centeredFee (8193+j)
      (up (raw ({width}*i.val+j)) ({trim}-{width}*i.val))
      (up (raw ({width}*i.val+(j+1))) ({trim}-{width}*i.val))) ≤ price i := by
  let start := {width}*i.val
  let base := {base}+start
  let leftCount := {cut}-start
  let shift := {spread}-start
  let Y := {trim}-start
  let fees := fun j => raw (start+j)
  have inside := i.isLt
  have startFits : start≤{spread} := by dsimp [start]; omega
  have leftEnd : start+leftCount={cut} := by dsimp [leftCount]; omega
  have baseCut : base+leftCount=10000 := by dsimp [base]; omega
  have first : base+shift=8193 := by dsimp [base,shift]; omega
  have count : leftCount+{tail}={size}-start := by dsimp [leftCount]; omega
  have last : fees (leftCount+{tail})=0 := by
    have final : start+(leftCount+{tail})={size} := by omega
    simp [fees,raw,final]
  have left : SharedMoments.sumFromAt base fees 0 leftCount=record i :=
    (SharedMoments.sumFromAt_shift {base} raw start leftCount).symm.trans (leftAt i)
  have right : SharedMoments.sumFromAt (base+leftCount) (fun j => fees (leftCount+j)) 0 {tail}=rightWords := by
    rw [baseCut]
    have same (j : ℕ) : fees (leftCount+j)=raw ({cut}+j) := by dsimp [fees]; rw [←Nat.add_assoc,leftEnd]
    simp only [same]
    exact (SharedMoments.sumFromAt_shift {base} raw {cut} {tail}).symm.trans rightChecked
  have tick (j : ℕ) (mem : j∈range (leftCount+{tail})) : centeredUpperTicks (base+shift+j+1)≤21100500 := by
    have within := mem_range.mp mem
    rw [first]
    exact compressed_tail_ticks_through30896 (by omega) (by omega)
  have room : twoPanelTailCap (fees 0) base leftCount {tail} shift Y 21100500 (record i) rightWords≤price i := by
    simpa only [fees,Nat.add_zero,CapOK] using cap_checked i
  have bound := centered_tail_le_of_panels fees (by dsimp [base]; omega) (by dsimp [Y]; omega)
    (by rw [first]; decide) last tick left right room
  simpa only [first,count,start,fees,Y] using bound

#print axioms tail_cost

end {NS}.{name}
'''


def prepare_tails(prices):
    write(f'{PREFIX}WideTail', tail_source(4, 29504, 31168, prices[:416], 'Wide'))
    write(f'{PREFIX}UnitTail', tail_source(1, 31168, 31296, prices[416:], 'Unit'))


def prepare_heads(groups):
    raw = [word for word, in iter_unpack('<Q', (DATA/'head-envelopes.bin').read_bytes())]
    count = len(groups)
    if len(raw) != HEAD * count:
        raise ValueError('incorrect number of head envelope fees')
    masses = [int.from_bytes(word, 'little') for word, in iter_unpack(
        '16s', (BRIDGE/'head-chords/bank-masses.bin').read_bytes())]
    stops = ','.join(str(g['stop']) for g in groups)
    prices = ','.join(str(g['cost']) for g in groups)
    seams = ','.join(str(g['seam']) for g in groups)
    write(f'{PREFIX}HeadData', f'''import OppermannP2.{PREFIX}Data

namespace {NS}.Head

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000

private def words : WordTree := rebate800FeeTape% "head-envelopes.bin", {len(raw)}, 8

def tape (t k : ℕ) : ℕ := wordAt words ({HEAD}*t+(k-1600))

def panel (i : Fin 544) : ℕ :=
  ((#[{stops}] : Array ℕ).findIdx? (fun stop => i.val<stop)).getD {count}

theorem panel_fit : ∀ i : Fin 544, panel i<{count} := by decide +kernel

def prices (i : ℕ) : ℕ := (#[{prices}] : Array ℕ)[i]!
def seams (i : ℕ) : ℕ := (#[{seams}] : Array ℕ)[i]!

theorem seam_eq : ∀ i : Fin {count}, tape i.val 8192=seams i.val := by decide +kernel

end {NS}.Head
''')
    for i in range(count):
        parts = '\n'.join(head_receipt(raw[HEAD*i:HEAD*(i+1)], masses, i))
        write(f'{PREFIX}HeadParts/Tape{i}', f'''import OppermannP2.{PREFIX}HeadData

namespace {NS}.Head

open CompressedTail (costWindow joinCost middleCharge centeredCharge headPrefix headPrefix_of_replay)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option exponentiation.threshold 1500000

{parts}

end {NS}.Head
''')
    imports = '\n'.join(f'import OppermannP2.{PREFIX}HeadParts.Tape{i}' for i in range(count))
    cases = '\n'.join(f'  · exact cost{i}' for i in range(count))
    write(f'{PREFIX}Head', f'''{imports}

namespace {NS}.Head

open CompressedTail (headPrefix)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000
attribute [local irreducible] headPrefix tape

theorem head_cost (i : Fin {count}) : headPrefix (tape i.val)=prices i.val := by
  fin_cases i
{cases}

#print axioms head_cost

end {NS}.Head
''')


def prepare_room(guard, reserve):
    blocks = checked_blocks(544, 'RowRoom', 'room_checked')
    write(f'{PREFIX}Room', f'''import OppermannP2.{PREFIX}Bounds
import OppermannP2.HalfTerminalQuadraticRebate800SharedReads

namespace {NS}

open HalfJoint (grossWord)
open Rebate800Budget (rowLo rowHi trimAt square)
open Rebate800Schedule (count level recordedStage State)
open private cachedBase cachedBase_eq from OppermannP2.HalfTerminalQuadraticRebate800Budget

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

private def RowRoom (i : Fin 544) : Prop :=
  charge i+{guard}*243+square i+{reserve} ≤ grossWord (cachedBase (rowLo i)) (rowHi i) (trimAt i)

private noncomputable instance (i : Fin 544) : Decidable (RowRoom i) := Nat.decLe _ _

{blocks}
theorem margin_room (i : Fin 544) :
    charge i+{guard}*243+square i+{reserve} ≤ grossWord (baseWord (rowLo i)) (rowHi i) (trimAt i) := by
  simpa only [RowRoom,cachedBase_eq] using room_checked i

def GuardedReads (n : ℕ) : Prop :=
  ∀ i, InFiniteScore (rowLo i) (rowHi i) n → ∀ A, A=n^2 ∨ A=n*(n+1) →
    ∀ k, 1600 ≤ k → k < trimAt i →
      ∃ slot offset words, slot ≤ count ∧ level (recordedStage slot) ≤ k ∧ offset ≤ 512 ∧
        State n A (rowLo i) slot words ∧
        rawOffer words (feeAddress (rowLo i) k offset) (rowHi i-rowLo i+offset) ≤
          trimAt i*(fees i k+{guard})

theorem holdsAt_of_physical_reads {{n : ℕ}} (band : InFiniteScore 29504 31296 n) (reads : GuardedReads n) :
    HoldsAt n := by
  apply Rebate800SharedReads.holdsAt_of_fee_room (guard:={guard}) band fees charge centered_le_charge ?_ reads
  intro i
  exact (show charge i+{guard}*243+square i < charge i+{guard}*243+square i+{reserve} by omega).trans_le (margin_room i)

#print axioms margin_room
#print axioms holdsAt_of_physical_reads

end {NS}
''')


if __name__ == '__main__':
    values = json.loads((DATA / 'fee-envelopes.json').read_text())
    prepare_tails(values['tail_prices'])
    prepare_heads(values['groups'])
    spare = values['reserve'] + min(group['slack'] for group in values['groups'])
    prepare_room(values['guard'], spare)
