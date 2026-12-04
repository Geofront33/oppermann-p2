import OppermannP2.HalfTerminalQuadraticRebate800FeeBounds
import OppermannP2.HalfTerminalQuadraticRebate800SharedReads

namespace OppermannP2.HalfTerminalQuadratic.Rebate800FeeData

open HalfJoint (grossWord)
open Rebate800Budget (rowLo rowHi trimAt square)
open Rebate800Schedule (count level recordedStage State)
open private cachedBase cachedBase_eq from OppermannP2.HalfTerminalQuadraticRebate800Budget

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

private def RowRoom (i : Fin 544) : Prop :=
  charge i+667*243+square i+1218699 ≤ grossWord (cachedBase (rowLo i)) (rowHi i) (trimAt i)

private noncomputable instance (i : Fin 544) : Decidable (RowRoom i) := Nat.decLe _ _

private def Block (g : Fin 17) : Prop :=
  ∀ j : Fin 32, RowRoom ⟨32*g.val+j.val,by omega⟩

private theorem room_checkedPart0 : Block 0 := by
  unfold Block
  decide +kernel

private theorem room_checkedPart1 : Block 1 := by
  unfold Block
  decide +kernel

private theorem room_checkedPart2 : Block 2 := by
  unfold Block
  decide +kernel

private theorem room_checkedPart3 : Block 3 := by
  unfold Block
  decide +kernel

private theorem room_checkedPart4 : Block 4 := by
  unfold Block
  decide +kernel

private theorem room_checkedPart5 : Block 5 := by
  unfold Block
  decide +kernel

private theorem room_checkedPart6 : Block 6 := by
  unfold Block
  decide +kernel

private theorem room_checkedPart7 : Block 7 := by
  unfold Block
  decide +kernel

private theorem room_checkedPart8 : Block 8 := by
  unfold Block
  decide +kernel

private theorem room_checkedPart9 : Block 9 := by
  unfold Block
  decide +kernel

private theorem room_checkedPart10 : Block 10 := by
  unfold Block
  decide +kernel

private theorem room_checkedPart11 : Block 11 := by
  unfold Block
  decide +kernel

private theorem room_checkedPart12 : Block 12 := by
  unfold Block
  decide +kernel

private theorem room_checkedPart13 : Block 13 := by
  unfold Block
  decide +kernel

private theorem room_checkedPart14 : Block 14 := by
  unfold Block
  decide +kernel

private theorem room_checkedPart15 : Block 15 := by
  unfold Block
  decide +kernel

private theorem room_checkedPart16 : Block 16 := by
  unfold Block
  decide +kernel

private theorem checkedBlock (g : Fin 17) : Block g := by
  fin_cases g
  · exact room_checkedPart0
  · exact room_checkedPart1
  · exact room_checkedPart2
  · exact room_checkedPart3
  · exact room_checkedPart4
  · exact room_checkedPart5
  · exact room_checkedPart6
  · exact room_checkedPart7
  · exact room_checkedPart8
  · exact room_checkedPart9
  · exact room_checkedPart10
  · exact room_checkedPart11
  · exact room_checkedPart12
  · exact room_checkedPart13
  · exact room_checkedPart14
  · exact room_checkedPart15
  · exact room_checkedPart16

private theorem room_checked (i : Fin 544) : RowRoom i := by
  have inside := i.isLt
  let g : Fin 17 := ⟨i.val/32,by omega⟩
  let j : Fin 32 := ⟨i.val%32,Nat.mod_lt _ (by decide)⟩
  have same : (⟨32*g.val+j.val,by omega⟩ : Fin 544)=i := Fin.ext (Nat.div_add_mod i.val 32)
  simpa only [same] using checkedBlock g j

theorem margin_room (i : Fin 544) :
    charge i+667*243+square i+1218699 ≤ grossWord (baseWord (rowLo i)) (rowHi i) (trimAt i) := by
  simpa only [RowRoom,cachedBase_eq] using room_checked i

def GuardedReads (n : ℕ) : Prop :=
  ∀ i, InFiniteScore (rowLo i) (rowHi i) n → ∀ A, A=n^2 ∨ A=n*(n+1) →
    ∀ k, 1600 ≤ k → k < trimAt i →
      ∃ slot offset words, slot ≤ count ∧ level (recordedStage slot) ≤ k ∧ offset ≤ 512 ∧
        State n A (rowLo i) slot words ∧
        rawOffer words (feeAddress (rowLo i) k offset) (rowHi i-rowLo i+offset) ≤
          trimAt i*(fees i k+667)

theorem holdsAt_of_physical_reads {n : ℕ} (band : InFiniteScore 29504 31296 n) (reads : GuardedReads n) :
    HoldsAt n := by
  apply Rebate800SharedReads.holdsAt_of_fee_room (guard:=667) band fees charge centered_le_charge ?_ reads
  intro i
  exact (show charge i+667*243+square i < charge i+667*243+square i+1218699 by omega).trans_le (margin_room i)

#print axioms margin_room
#print axioms holdsAt_of_physical_reads

end OppermannP2.HalfTerminalQuadratic.Rebate800FeeData
