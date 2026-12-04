import OppermannP2.HalfTableHighD3Stages.D9UnitBankEarlyPart0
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

theorem table_sound (i : Fin 50) {n A a : ℕ}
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

theorem bank_sound {q n A a : ℕ} (lo : 233≤q) (hi : q≤384)
    (large : 2^48≤n) (master : a≤14432) (height : 2^a≤((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix q) (expandQuarter (bank q)) := by
  unfold bank
  split
  · rename_i inside
    have index : q=233+(q-233) := by omega
    convert table_sound ⟨q-233,inside⟩ large master height using 2
  · exact D9UnitBank282.bank_sound (by omega) hi large master height

private def lowerLane : ℕ → ℕ
  | 0 => packedLowerTail% D9UnitBankEarlyPart0.rows ⟨0,by decide⟩, 6302
  | 1 => packedLowerTail% D9UnitBankEarlyPart0.rows ⟨1,by decide⟩, 6302
  | 2 => packedLowerTail% D9UnitBankEarlyPart0.rows ⟨2,by decide⟩, 6302
  | 3 => packedLowerTail% D9UnitBankEarlyPart0.rows ⟨3,by decide⟩, 6302
  | 4 => packedLowerTail% D9UnitBankEarlyPart0.rows ⟨4,by decide⟩, 6302
  | 5 => packedLowerTail% D9UnitBankEarlyPart0.rows ⟨5,by decide⟩, 6302
  | 6 => packedLowerTail% D9UnitBankEarlyPart0.rows ⟨6,by decide⟩, 6302
  | 7 => packedLowerTail% D9UnitBankEarlyPart0.rows ⟨7,by decide⟩, 6302
  | 8 => packedLowerTail% D9UnitBankEarlyPart0.rows ⟨8,by decide⟩, 6302
  | 9 => packedLowerTail% D9UnitBankEarlyPart0.rows ⟨9,by decide⟩, 6302
  | 10 => packedLowerTail% D9UnitBankEarlyPart0.rows ⟨10,by decide⟩, 6302
  | 11 => packedLowerTail% D9UnitBankEarlyPart0.rows ⟨11,by decide⟩, 6302
  | 12 => packedLowerTail% D9UnitBankEarlyPart0.rows ⟨12,by decide⟩, 6302
  | 13 => packedLowerTail% D9UnitBankEarlyPart0.rows ⟨13,by decide⟩, 6302
  | 14 => packedLowerTail% D9UnitBankEarlyPart0.rows ⟨14,by decide⟩, 6302
  | 15 => packedLowerTail% D9UnitBankEarlyPart0.rows ⟨15,by decide⟩, 6302
  | 16 => packedLowerTail% D9UnitBankEarlyPart0.rows ⟨16,by decide⟩, 6302
  | 17 => packedLowerTail% D9UnitBankEarlyPart0.rows ⟨17,by decide⟩, 6302
  | 18 => packedLowerTail% D9UnitBankEarlyPart0.rows ⟨18,by decide⟩, 6302
  | 19 => packedLowerTail% D9UnitBankEarlyPart0.rows ⟨19,by decide⟩, 6302
  | 20 => packedLowerTail% D9UnitBankEarlyPart0.rows ⟨20,by decide⟩, 6302
  | 21 => packedLowerTail% D9UnitBankEarlyPart0.rows ⟨21,by decide⟩, 6302
  | 22 => packedLowerTail% D9UnitBankEarlyPart0.rows ⟨22,by decide⟩, 6302
  | 23 => packedLowerTail% D9UnitBankEarlyPart0.rows ⟨23,by decide⟩, 6302
  | 24 => packedLowerTail% D9UnitBankEarlyPart1.rows ⟨0,by decide⟩, 6302
  | 25 => packedLowerTail% D9UnitBankEarlyPart1.rows ⟨1,by decide⟩, 6302
  | 26 => packedLowerTail% D9UnitBankEarlyPart1.rows ⟨2,by decide⟩, 6302
  | 27 => packedLowerTail% D9UnitBankEarlyPart1.rows ⟨3,by decide⟩, 6302
  | 28 => packedLowerTail% D9UnitBankEarlyPart1.rows ⟨4,by decide⟩, 6302
  | 29 => packedLowerTail% D9UnitBankEarlyPart1.rows ⟨5,by decide⟩, 6302
  | 30 => packedLowerTail% D9UnitBankEarlyPart1.rows ⟨6,by decide⟩, 6302
  | 31 => packedLowerTail% D9UnitBankEarlyPart1.rows ⟨7,by decide⟩, 6302
  | 32 => packedLowerTail% D9UnitBankEarlyPart1.rows ⟨8,by decide⟩, 6302
  | 33 => packedLowerTail% D9UnitBankEarlyPart1.rows ⟨9,by decide⟩, 6302
  | 34 => packedLowerTail% D9UnitBankEarlyPart1.rows ⟨10,by decide⟩, 6302
  | 35 => packedLowerTail% D9UnitBankEarlyPart1.rows ⟨11,by decide⟩, 6302
  | 36 => packedLowerTail% D9UnitBankEarlyPart1.rows ⟨12,by decide⟩, 6302
  | 37 => packedLowerTail% D9UnitBankEarlyPart1.rows ⟨13,by decide⟩, 6302
  | 38 => packedLowerTail% D9UnitBankEarlyPart1.rows ⟨14,by decide⟩, 6302
  | 39 => packedLowerTail% D9UnitBankEarlyPart1.rows ⟨15,by decide⟩, 6302
  | 40 => packedLowerTail% D9UnitBankEarlyPart1.rows ⟨16,by decide⟩, 6302
  | 41 => packedLowerTail% D9UnitBankEarlyPart1.rows ⟨17,by decide⟩, 6302
  | 42 => packedLowerTail% D9UnitBankEarlyPart1.rows ⟨18,by decide⟩, 6302
  | 43 => packedLowerTail% D9UnitBankEarlyPart1.rows ⟨19,by decide⟩, 6302
  | 44 => packedLowerTail% D9UnitBankEarlyPart1.rows ⟨20,by decide⟩, 6302
  | 45 => packedLowerTail% D9UnitBankEarlyPart1.rows ⟨21,by decide⟩, 6302
  | 46 => packedLowerTail% D9UnitBankEarlyPart1.rows ⟨22,by decide⟩, 6302
  | 47 => packedLowerTail% D9UnitBankEarlyPart1.rows ⟨23,by decide⟩, 6302
  | 48 => packedLowerTail% D9UnitBankEarlyPart1.rows ⟨24,by decide⟩, 6302
  | 49 => packedLowerTail% D9UnitBankEarlyPart1.rows ⟨25,by decide⟩, 6302
  | _ => 0

def read (q : ℕ) : Table :=
  if q-233<50 then fun _ addr => digit (lowerLane (q-233)) ((addr+3)/4-6302)
  else D9UnitBank282.read q

private theorem lowerLane_eq (i : Fin 50) : drop (lane (rows i) false) 6302=lowerLane i.val := by
  fin_cases i <;> rfl

theorem read_correct {q addr : ℕ} (lo : 233≤q) (hi : q≤384) (live : 6302≤(addr+3)/4) :
    read q false addr=expandQuarter (bank q) false addr := by
  by_cases inside : q-233<50
  · rw [read,if_pos inside,bank,dite_eq_left inside,←lowerLane_eq ⟨q-233,inside⟩]
    simp [expandQuarter,digit_drop,Nat.add_sub_of_le live,OppermannP2.HalfTable.Packed.read]
  · rw [read,if_neg inside,bank,dite_eq_right inside]
    exact D9UnitBank282.read_correct (by omega) hi live

#print axioms read_correct
#print axioms bank_sound

end OppermannP2.HalfTable.Packed.D9UnitBankEarly
