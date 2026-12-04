import OppermannP2.HalfTableHighD3Stages.D9UnitBank282Part0
import OppermannP2.HalfTableHighD3Stages.D9UnitBank282Part1
import OppermannP2.HalfTableHighD3Stages.D9UnitBank282Part2
import OppermannP2.HalfTableHighD3Stages.D9UnitBank282Part3
import OppermannP2.HalfTableHighReadout

namespace OppermannP2.HalfTable.Packed.D9UnitBank282

open LegendreP2.FiniteSieve.SimdWords (digit drop digit_drop)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable def rows (i : Fin 102) : Rows :=
  if p0 : i.val<30 then D9UnitBank282Part0.rows ⟨i.val,by omega⟩
  else
  if p1 : i.val<62 then D9UnitBank282Part1.rows ⟨i.val-30,by omega⟩
  else
  if p2 : i.val<94 then D9UnitBank282Part2.rows ⟨i.val-62,by omega⟩
  else
  D9UnitBank282Part3.rows ⟨i.val-94,by omega⟩

theorem table_sound (i : Fin 102) {n A a : ℕ}
    (large : 2^48≤n) (master : a≤14432) (height : 2^a≤((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix (283+i.val)) (expandQuarter (rows i)) := by
  unfold rows
  split
  · exact D9UnitBank282Part0.table_sound ⟨i.val,by omega⟩ large master height
  split
  · have address : 283+i.val=313+(i.val-30) := by omega
    rw [address]
    exact D9UnitBank282Part1.table_sound ⟨i.val-30,by omega⟩ large master height
  split
  · have address : 283+i.val=345+(i.val-62) := by omega
    rw [address]
    exact D9UnitBank282Part2.table_sound ⟨i.val-62,by omega⟩ large master height
  have address : 283+i.val=377+(i.val-94) := by omega
  rw [address]
  exact D9UnitBank282Part3.table_sound ⟨i.val-94,by omega⟩ large master height

noncomputable def bank (q : ℕ) : Rows :=
  if h : q-283<102 then rows ⟨q-283,h⟩ else (0,0)

theorem bank_sound {q n A a : ℕ} (lo : 283≤q) (hi : q≤384)
    (large : 2^48≤n) (master : a≤14432) (height : 2^a≤((n+1)^2-1)^4) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix q) (expandQuarter (bank q)) := by
  have inside : q-283<102 := by omega
  have index : q=283+(q-283) := by omega
  rw [bank,dite_eq_left inside]
  convert table_sound ⟨q-283,inside⟩ large master height using 2

private def lowerLane : ℕ → ℕ
  | 0 => packedLowerTail% D9UnitBank282Part0.rows ⟨0,by decide⟩, 6302
  | 1 => packedLowerTail% D9UnitBank282Part0.rows ⟨1,by decide⟩, 6302
  | 2 => packedLowerTail% D9UnitBank282Part0.rows ⟨2,by decide⟩, 6302
  | 3 => packedLowerTail% D9UnitBank282Part0.rows ⟨3,by decide⟩, 6302
  | 4 => packedLowerTail% D9UnitBank282Part0.rows ⟨4,by decide⟩, 6302
  | 5 => packedLowerTail% D9UnitBank282Part0.rows ⟨5,by decide⟩, 6302
  | 6 => packedLowerTail% D9UnitBank282Part0.rows ⟨6,by decide⟩, 6302
  | 7 => packedLowerTail% D9UnitBank282Part0.rows ⟨7,by decide⟩, 6302
  | 8 => packedLowerTail% D9UnitBank282Part0.rows ⟨8,by decide⟩, 6302
  | 9 => packedLowerTail% D9UnitBank282Part0.rows ⟨9,by decide⟩, 6302
  | 10 => packedLowerTail% D9UnitBank282Part0.rows ⟨10,by decide⟩, 6302
  | 11 => packedLowerTail% D9UnitBank282Part0.rows ⟨11,by decide⟩, 6302
  | 12 => packedLowerTail% D9UnitBank282Part0.rows ⟨12,by decide⟩, 6302
  | 13 => packedLowerTail% D9UnitBank282Part0.rows ⟨13,by decide⟩, 6302
  | 14 => packedLowerTail% D9UnitBank282Part0.rows ⟨14,by decide⟩, 6302
  | 15 => packedLowerTail% D9UnitBank282Part0.rows ⟨15,by decide⟩, 6302
  | 16 => packedLowerTail% D9UnitBank282Part0.rows ⟨16,by decide⟩, 6302
  | 17 => packedLowerTail% D9UnitBank282Part0.rows ⟨17,by decide⟩, 6302
  | 18 => packedLowerTail% D9UnitBank282Part0.rows ⟨18,by decide⟩, 6302
  | 19 => packedLowerTail% D9UnitBank282Part0.rows ⟨19,by decide⟩, 6302
  | 20 => packedLowerTail% D9UnitBank282Part0.rows ⟨20,by decide⟩, 6302
  | 21 => packedLowerTail% D9UnitBank282Part0.rows ⟨21,by decide⟩, 6302
  | 22 => packedLowerTail% D9UnitBank282Part0.rows ⟨22,by decide⟩, 6302
  | 23 => packedLowerTail% D9UnitBank282Part0.rows ⟨23,by decide⟩, 6302
  | 24 => packedLowerTail% D9UnitBank282Part0.rows ⟨24,by decide⟩, 6302
  | 25 => packedLowerTail% D9UnitBank282Part0.rows ⟨25,by decide⟩, 6302
  | 26 => packedLowerTail% D9UnitBank282Part0.rows ⟨26,by decide⟩, 6302
  | 27 => packedLowerTail% D9UnitBank282Part0.rows ⟨27,by decide⟩, 6302
  | 28 => packedLowerTail% D9UnitBank282Part0.rows ⟨28,by decide⟩, 6302
  | 29 => packedLowerTail% D9UnitBank282Part0.rows ⟨29,by decide⟩, 6302
  | 30 => packedLowerTail% D9UnitBank282Part1.rows ⟨0,by decide⟩, 6302
  | 31 => packedLowerTail% D9UnitBank282Part1.rows ⟨1,by decide⟩, 6302
  | 32 => packedLowerTail% D9UnitBank282Part1.rows ⟨2,by decide⟩, 6302
  | 33 => packedLowerTail% D9UnitBank282Part1.rows ⟨3,by decide⟩, 6302
  | 34 => packedLowerTail% D9UnitBank282Part1.rows ⟨4,by decide⟩, 6302
  | 35 => packedLowerTail% D9UnitBank282Part1.rows ⟨5,by decide⟩, 6302
  | 36 => packedLowerTail% D9UnitBank282Part1.rows ⟨6,by decide⟩, 6302
  | 37 => packedLowerTail% D9UnitBank282Part1.rows ⟨7,by decide⟩, 6302
  | 38 => packedLowerTail% D9UnitBank282Part1.rows ⟨8,by decide⟩, 6302
  | 39 => packedLowerTail% D9UnitBank282Part1.rows ⟨9,by decide⟩, 6302
  | 40 => packedLowerTail% D9UnitBank282Part1.rows ⟨10,by decide⟩, 6302
  | 41 => packedLowerTail% D9UnitBank282Part1.rows ⟨11,by decide⟩, 6302
  | 42 => packedLowerTail% D9UnitBank282Part1.rows ⟨12,by decide⟩, 6302
  | 43 => packedLowerTail% D9UnitBank282Part1.rows ⟨13,by decide⟩, 6302
  | 44 => packedLowerTail% D9UnitBank282Part1.rows ⟨14,by decide⟩, 6302
  | 45 => packedLowerTail% D9UnitBank282Part1.rows ⟨15,by decide⟩, 6302
  | 46 => packedLowerTail% D9UnitBank282Part1.rows ⟨16,by decide⟩, 6302
  | 47 => packedLowerTail% D9UnitBank282Part1.rows ⟨17,by decide⟩, 6302
  | 48 => packedLowerTail% D9UnitBank282Part1.rows ⟨18,by decide⟩, 6302
  | 49 => packedLowerTail% D9UnitBank282Part1.rows ⟨19,by decide⟩, 6302
  | 50 => packedLowerTail% D9UnitBank282Part1.rows ⟨20,by decide⟩, 6302
  | 51 => packedLowerTail% D9UnitBank282Part1.rows ⟨21,by decide⟩, 6302
  | 52 => packedLowerTail% D9UnitBank282Part1.rows ⟨22,by decide⟩, 6302
  | 53 => packedLowerTail% D9UnitBank282Part1.rows ⟨23,by decide⟩, 6302
  | 54 => packedLowerTail% D9UnitBank282Part1.rows ⟨24,by decide⟩, 6302
  | 55 => packedLowerTail% D9UnitBank282Part1.rows ⟨25,by decide⟩, 6302
  | 56 => packedLowerTail% D9UnitBank282Part1.rows ⟨26,by decide⟩, 6302
  | 57 => packedLowerTail% D9UnitBank282Part1.rows ⟨27,by decide⟩, 6302
  | 58 => packedLowerTail% D9UnitBank282Part1.rows ⟨28,by decide⟩, 6302
  | 59 => packedLowerTail% D9UnitBank282Part1.rows ⟨29,by decide⟩, 6302
  | 60 => packedLowerTail% D9UnitBank282Part1.rows ⟨30,by decide⟩, 6302
  | 61 => packedLowerTail% D9UnitBank282Part1.rows ⟨31,by decide⟩, 6302
  | 62 => packedLowerTail% D9UnitBank282Part2.rows ⟨0,by decide⟩, 6302
  | 63 => packedLowerTail% D9UnitBank282Part2.rows ⟨1,by decide⟩, 6302
  | 64 => packedLowerTail% D9UnitBank282Part2.rows ⟨2,by decide⟩, 6302
  | 65 => packedLowerTail% D9UnitBank282Part2.rows ⟨3,by decide⟩, 6302
  | 66 => packedLowerTail% D9UnitBank282Part2.rows ⟨4,by decide⟩, 6302
  | 67 => packedLowerTail% D9UnitBank282Part2.rows ⟨5,by decide⟩, 6302
  | 68 => packedLowerTail% D9UnitBank282Part2.rows ⟨6,by decide⟩, 6302
  | 69 => packedLowerTail% D9UnitBank282Part2.rows ⟨7,by decide⟩, 6302
  | 70 => packedLowerTail% D9UnitBank282Part2.rows ⟨8,by decide⟩, 6302
  | 71 => packedLowerTail% D9UnitBank282Part2.rows ⟨9,by decide⟩, 6302
  | 72 => packedLowerTail% D9UnitBank282Part2.rows ⟨10,by decide⟩, 6302
  | 73 => packedLowerTail% D9UnitBank282Part2.rows ⟨11,by decide⟩, 6302
  | 74 => packedLowerTail% D9UnitBank282Part2.rows ⟨12,by decide⟩, 6302
  | 75 => packedLowerTail% D9UnitBank282Part2.rows ⟨13,by decide⟩, 6302
  | 76 => packedLowerTail% D9UnitBank282Part2.rows ⟨14,by decide⟩, 6302
  | 77 => packedLowerTail% D9UnitBank282Part2.rows ⟨15,by decide⟩, 6302
  | 78 => packedLowerTail% D9UnitBank282Part2.rows ⟨16,by decide⟩, 6302
  | 79 => packedLowerTail% D9UnitBank282Part2.rows ⟨17,by decide⟩, 6302
  | 80 => packedLowerTail% D9UnitBank282Part2.rows ⟨18,by decide⟩, 6302
  | 81 => packedLowerTail% D9UnitBank282Part2.rows ⟨19,by decide⟩, 6302
  | 82 => packedLowerTail% D9UnitBank282Part2.rows ⟨20,by decide⟩, 6302
  | 83 => packedLowerTail% D9UnitBank282Part2.rows ⟨21,by decide⟩, 6302
  | 84 => packedLowerTail% D9UnitBank282Part2.rows ⟨22,by decide⟩, 6302
  | 85 => packedLowerTail% D9UnitBank282Part2.rows ⟨23,by decide⟩, 6302
  | 86 => packedLowerTail% D9UnitBank282Part2.rows ⟨24,by decide⟩, 6302
  | 87 => packedLowerTail% D9UnitBank282Part2.rows ⟨25,by decide⟩, 6302
  | 88 => packedLowerTail% D9UnitBank282Part2.rows ⟨26,by decide⟩, 6302
  | 89 => packedLowerTail% D9UnitBank282Part2.rows ⟨27,by decide⟩, 6302
  | 90 => packedLowerTail% D9UnitBank282Part2.rows ⟨28,by decide⟩, 6302
  | 91 => packedLowerTail% D9UnitBank282Part2.rows ⟨29,by decide⟩, 6302
  | 92 => packedLowerTail% D9UnitBank282Part2.rows ⟨30,by decide⟩, 6302
  | 93 => packedLowerTail% D9UnitBank282Part2.rows ⟨31,by decide⟩, 6302
  | 94 => packedLowerTail% D9UnitBank282Part3.rows ⟨0,by decide⟩, 6302
  | 95 => packedLowerTail% D9UnitBank282Part3.rows ⟨1,by decide⟩, 6302
  | 96 => packedLowerTail% D9UnitBank282Part3.rows ⟨2,by decide⟩, 6302
  | 97 => packedLowerTail% D9UnitBank282Part3.rows ⟨3,by decide⟩, 6302
  | 98 => packedLowerTail% D9UnitBank282Part3.rows ⟨4,by decide⟩, 6302
  | 99 => packedLowerTail% D9UnitBank282Part3.rows ⟨5,by decide⟩, 6302
  | 100 => packedLowerTail% D9UnitBank282Part3.rows ⟨6,by decide⟩, 6302
  | 101 => packedLowerTail% D9UnitBank282Part3.rows ⟨7,by decide⟩, 6302
  | _ => 0

def read (q : ℕ) : Table := fun _ addr => digit (lowerLane (q-283)) ((addr+3)/4-6302)

private theorem lowerLane_eq (i : Fin 102) : drop (lane (rows i) false) 6302=lowerLane i.val := by
  fin_cases i <;> rfl

theorem read_correct {q addr : ℕ} (lo : 283≤q) (hi : q≤384) (live : 6302≤(addr+3)/4) :
    read q false addr=expandQuarter (bank q) false addr := by
  have index : q-283<102 := by omega
  rw [read,bank,dite_eq_left index,←lowerLane_eq ⟨q-283,index⟩]
  simp [expandQuarter,digit_drop,Nat.add_sub_of_le live,OppermannP2.HalfTable.Packed.read]

#print axioms read_correct
#print axioms bank_sound

end OppermannP2.HalfTable.Packed.D9UnitBank282
