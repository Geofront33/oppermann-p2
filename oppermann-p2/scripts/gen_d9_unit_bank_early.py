#!/usr/bin/env python3
"""Generate the lower unit-score rows missing from the cutoff-282 D3 bank."""

from gen_d9_cutoff333_band import write_source
from gen_terminal_bands import LEAN


STAGES = LEAN / "HalfTableHighD3Stages"
PARTS = [(233, 257), (257, 283)]
SLICE = 6302


def existing_row(q):
    if q == 282:
        return (
            "TerminalCutoff282.output",
            "(runQuarter4_join 7229 88 192 2 _ _ _ MiddleQuarter280.seed_checked TerminalCutoff282.replay_checked)",
        )
    if q == 280:
        return "HighQuarterStride280.output", "HighQuarterStride280.joined"
    delta = q-216
    return (
        f"HighQuarterStride280.row{delta}",
        f"(runQuarter4_join 7229 88 128 {delta} _ _ _ HighQuarterStride216.joined HighQuarterStride280.checked{delta})",
    )


def row(q):
    if q == 282 or q%8 == 0:
        return existing_row(q)
    base = q//8*8
    delta = q-base
    size = 1 if base == 280 else 7
    label = f"D9LowUnitFrom{base}"
    word = "output" if delta == size else f"row{delta}"
    proof = "checked" if delta == size else f"checked{delta}"
    return (
        f"{label}.{word}",
        f"(runQuarter4_join 7229 88 {base-88} {delta} _ _ _ {existing_row(base)[1]} {label}.{proof})",
    )


def piece(k, lo, hi):
    name = f"D9UnitBankEarlyPart{k}"
    blocks = sorted({q//8*8 for q in range(lo,hi) if q%8 != 0 and q != 282})
    stages = "\n\n".join(f"""namespace D9LowUnitFrom{base}
checkPackedQuarterStrideStage% 7229, {base}, {1 if base == 280 else 7}, 1, {existing_row(base)[0]}
end D9LowUnitFrom{base}""" for base in blocks)
    words=",\n  ".join(row(q)[0] for q in range(lo,hi))
    sound = "\n".join(f"  · exact HighD3QuarterStride.table_sound_from88 (len:={q-88}) large master height {row(q)[1]}"
                        for q in range(lo,hi))
    return f"""import OppermannP2.HalfTableHighD3Stages.TerminalCutoff282

/-! Lower unit-score cofactor rows extending the already checked D3 trajectory. -/

namespace OppermannP2.HalfTable.Packed

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

{stages}

namespace {name}

noncomputable def rows : Fin {hi-lo} → Rows := ![
  {words}]

theorem table_sound (i : Fin {hi-lo}) {{n A a : ℕ}}
    (large : 2^48≤n) (master : a≤14432) (height : 2^a≤((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix ({lo}+i.val)) (expandQuarter (rows i)) := by
  fin_cases i
{sound}

#print axioms table_sound

end {name}
end OppermannP2.HalfTable.Packed
"""


def union():
    lines = []
    for k,(lo,hi) in enumerate(PARTS):
        lines.extend(f"  | {q-233} => packedLowerTail% D9UnitBankEarlyPart{k}.rows ⟨{q-lo},by decide⟩, {SLICE}"
                     for q in range(lo,hi))
    lanes = "\n".join(lines)
    return f"""import OppermannP2.HalfTableHighD3Stages.D9UnitBankEarlyPart0
import OppermannP2.HalfTableHighD3Stages.D9UnitBankEarlyPart1
import OppermannP2.HalfTableHighD3Stages.D9UnitBank282

/-! Add the lower first-axis addresses to the existing unit-score bank. -/

namespace OppermannP2.HalfTable.Packed.D9UnitBankEarly

open LegendreP2.FiniteSieve.SimdWords (digit drop digit_drop)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable def rows (i : Fin 50) : Rows :=
  if h : i.val<24 then D9UnitBankEarlyPart0.rows ⟨i.val,h⟩
  else D9UnitBankEarlyPart1.rows ⟨i.val-24,by omega⟩

theorem table_sound (i : Fin 50) {{n A a : ℕ}}
    (large : 2^48≤n) (master : a≤14432) (height : 2^a≤((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix (233+i.val)) (expandQuarter (rows i)) := by
  unfold rows
  split
  · exact D9UnitBankEarlyPart0.table_sound ⟨i.val,by omega⟩ large master height
  have address : 233+i.val=257+(i.val-24) := by omega
  rw [address]
  exact D9UnitBankEarlyPart1.table_sound ⟨i.val-24,by omega⟩ large master height

noncomputable def bank (q : ℕ) : Rows :=
  if h : q-233<50 then rows ⟨q-233,h⟩ else D9UnitBank282.bank q

theorem bank_sound {{q n A a : ℕ}} (lo : 233≤q) (hi : q≤384)
    (large : 2^48≤n) (master : a≤14432) (height : 2^a≤((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix q) (expandQuarter (bank q)) := by
  unfold bank
  split
  · rename_i inside
    have index : q=233+(q-233) := by omega
    convert table_sound ⟨q-233,inside⟩ large master height using 2
  · exact D9UnitBank282.bank_sound (by omega) hi large master height

private def lowerLane : ℕ → ℕ
{lanes}
  | _ => 0

def read (q : ℕ) : Table :=
  if q-233<50 then fun _ addr => digit (lowerLane (q-233)) ((addr+3)/4-{SLICE})
  else D9UnitBank282.read q

private theorem lowerLane_eq (i : Fin 50) : drop (lane (rows i) false) {SLICE}=lowerLane i.val := by
  fin_cases i <;> rfl

theorem read_correct {{q addr : ℕ}} (lo : 233≤q) (hi : q≤384) (live : {SLICE}≤(addr+3)/4) :
    read q false addr=expandQuarter (bank q) false addr := by
  by_cases inside : q-233<50
  · rw [read,if_pos inside,bank,dite_eq_left inside,←lowerLane_eq ⟨q-233,inside⟩]
    simp [expandQuarter,digit_drop,Nat.add_sub_of_le live,OppermannP2.HalfTable.Packed.read]
  · rw [read,if_neg inside,bank,dite_eq_right inside]
    exact D9UnitBank282.read_correct (by omega) hi live

#print axioms read_correct
#print axioms bank_sound

end OppermannP2.HalfTable.Packed.D9UnitBankEarly
"""


def main():
    for k,(lo,hi) in enumerate(PARTS):
        write_source(STAGES / f"D9UnitBankEarlyPart{k}.lean", piece(k,lo,hi))
    write_source(STAGES / "D9UnitBankEarly.lean", union())


if __name__ == "__main__":
    main()
