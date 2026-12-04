import OppermannP2.HalfTerminalQuadraticStock64GroupedDebit
import OppermannP2.HalfTerminalQuadraticStock64HeadProgression

/-! Check one stage and address block using its ends, then charge it by moments. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open Finset

set_option Elab.async false

def rowAddress (i : Fin 99) (k : ℕ) : ℕ := feeAddress (rowAt i).lo k 0

private theorem rowAddress_mono (i : Fin 99) : Monotone (rowAddress i) := by
  intro k l h
  unfold rowAddress feeAddress
  omega

private theorem headPanel_mono (j : ℕ) : Monotone (headPanel j) := by
  intro x y order
  unfold headPanel
  exact Nat.div_le_div_right (Nat.sub_le_sub_right order _)

def stageAnchor (i : Fin 99) (k : ℕ) : ℤ :=
  let r := rowAt i
  (middleChord i k).feeStart (rowAddress i k) (r.hi-r.lo) (r.hi-400)

def stageIncrement (i : Fin 99) (k : ℕ) : ℤ :=
  let r := rowAt i
  (middleChord i k).feeStep (r.hi-r.lo) (r.hi-400)

def checkStageBlock (i : Fin 99) (stage start count : ℕ) : Bool :=
  let last := start+count-1
  decide (0 < count ∧ 1920 ≤ stage ∧ headLevel stage ≤ start ∧
    last < headLevel stage+headStageWidth stage ∧
    headPanel stage (rowAddress i start) = headPanel stage (rowAddress i last) ∧
    middleFirstAddress i start = rowAddress i start ∧ 0 ≤ stageAnchor i start ∧
    0 ≤ stageAnchor i start+stageIncrement i start*((count-1:ℕ):ℤ))

theorem stage_block_progression (i : Fin 99) {stage start count : ℕ}
    (accepted : checkStageBlock i stage start count=true) {j : ℕ} (live : j<count) :
    (middleFee i (start+j):ℤ)=stageAnchor i start+stageIncrement i start*(j:ℤ) := by
  obtain ⟨nonempty, stageLower, startLower, within, panelEnds, atStart, firstPositive, lastPositive⟩ :=
    of_decide_eq_true accepted
  have firstSlot : headSlot start = stage := by
    have belongs : start-headLevel stage < headStageWidth stage := by omega
    simpa only [Nat.add_sub_of_le startLower] using headSlot_at stageLower belongs
  have slot : headSlot (start+j)=stage := by
    have belongs : start+j-headLevel stage < headStageWidth stage := by omega
    have base : headLevel stage ≤ start+j := by omega
    simpa only [Nat.add_sub_of_le base] using headSlot_at stageLower belongs
  have panel : headPanel (headSlot start) (rowAddress i (start+j)) =
      headPanel (headSlot start) (rowAddress i start) := by
    rw [firstSlot]
    have mono := (headPanel_mono stage).comp (rowAddress_mono i)
    exact le_antisymm
      ((mono (show start+j ≤ start+count-1 by omega)).trans_eq panelEnds.symm)
      (mono (Nat.le_add_right _ _))
  have price := middleFee_add_of_same_chord i (slot.trans firstSlot.symm) panel atStart
  dsimp only at price
  have nonnegative : 0 ≤ stageAnchor i start+(j:ℤ)*stageIncrement i start := by
    by_cases up : 0 ≤ stageIncrement i start
    · exact add_nonneg firstPositive (mul_nonneg (Int.natCast_nonneg _) up)
    · have right : (j:ℤ) ≤ ((count-1:ℕ):ℤ) := by exact_mod_cast (show j ≤ count-1 by omega)
      have shift := mul_nonneg (sub_nonneg.mpr right) (neg_nonneg.mpr (le_of_not_ge up))
      nlinarith only [shift,lastPositive]
  have result : (middleFee i (start+j):ℤ) = stageAnchor i start+(j:ℤ)*stageIncrement i start := by
    rw [price]
    exact Int.toNat_of_nonneg nonnegative
  simpa only [mul_comm (j:ℤ)] using result

theorem charge_of_stage_block (i : Fin 99) {stage start count : ℕ} {fee : ℕ → ℕ}
    (startBound : 5120 ≤ start) (accepted : checkStageBlock i stage start count=true)
    (same : ∀ j<count, fee (start+j)=middleFee i (start+j)) :
    (∑ j ∈ range count, centeredFeeSharperLower (start+j) (fee (start+j)) (fee (start+(j+1)))) ≤
      groupedBlockCap start count (stageAnchor i start) (stageIncrement i start) (fee (start+count)) := by
  apply grouped_block_checked (fun j => fee (start+j)) startBound (of_decide_eq_true accepted).1
  intro j live
  have inside := mem_range.mp live
  rw [same j inside]
  exact stage_block_progression i accepted inside

#print axioms charge_of_stage_block

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
