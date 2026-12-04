import OppermannP2.HalfTerminalFiveSharedBatch

/-! A finite score interval can certify one variation multiplier for an entire batch. -/

namespace OppermannP2.HalfTerminalFive.SharedBatch

open Finset
open LegendreP2.Elementary (up)
open HalfTerminalQuadratic (centeredFee centeredUpperTicks centeredPrecision)
open private receiptWord from OppermannP2.HalfTerminalFiveMomentBudget
open private sum_range_eq_word from OppermannP2.HalfTerminalFiveMomentReceipts

set_option Elab.async false
set_option maxRecDepth 35000

def checkTicks (first past upper : ℕ) : Bool :=
  (List.range' first (past-first)).all fun k => decide (centeredUpperTicks k≤upper)

theorem ticks_of_check {first past upper k : ℕ} (early : first≤k) (late : k < past)
    (checked : checkTicks first past upper=true) : centeredUpperTicks k≤upper := by
  have included : k∈List.range' first (past-first) := List.mem_range'_1.mpr ⟨early,by omega⟩
  exact of_decide_eq_true (List.all_eq_true.mp checked k included)

theorem middle_cost_uniform {first count height shift maxShift upper : ℕ}
    {words : List ℕ} {ceiling : ℕ → ℕ}
    (pos : 0 < first) (heightPos : 0 < height) (chosen : shift ≤ maxShift)
    (within : upper≤centeredPrecision)
    (tickCheck : checkTicks (first+1) (first+count+maxShift+1) upper=true)
    (moments : ∀ r < 9, receiptWord words r=momentWordAt first count ceiling r)
    (fall : receiptPart 0 count (fun j => (ceiling j-ceiling (j+1))*upper)=receiptWord words 9)
    (rise : receiptPart 0 count (variationTerm ceiling false)=receiptWord words 10) :
    (∑ j∈range count, (centeredFee (first+j+shift)
      (up (ceiling j) height) (up (ceiling (j+1)) height):ℝ)) ≤
      middleBudget words count height shift := by
  have domain (j : ℕ) (_ : j∈range count) :
      (0:ℝ)<((first+j:ℕ):ℝ) ∧ ((first+j+shift:ℕ):ℝ)=((first+j:ℕ):ℝ)+shift :=
    ⟨by exact_mod_cast (by omega : 0 < first+j), by norm_cast⟩
  have tick (j : ℕ) (live : j∈range count) :
      centeredUpperTicks (first+j+shift+1)≤upper ∧ upper≤centeredPrecision := by
    have jSmall := mem_range.mp live
    exact ⟨ticks_of_check (by omega) (by omega) tickCheck,within⟩
  have fee := centeredFee_envelope_sum_le (range count) (fun j => first+j+shift)
    ceiling (fun j => ceiling (j+1)) (fun _ => upper) (fun j => (first+j:ℕ)) heightPos
    (Nat.cast_nonneg (α:=ℝ) shift) domain tick
  have decreases : (∑ j∈range count, ((ceiling j-ceiling (j+1):ℕ):ℝ)*upper)=
      (receiptWord words 9:ℝ) := by
    rw [←fall,←sum_range_eq_word,Nat.cast_sum]
    simp only [Nat.cast_mul]
  have increases : (∑ j∈range count, ((ceiling (j+1)-ceiling j:ℕ):ℝ))=
      (receiptWord words 10:ℝ) := by
    rw [←rise,←sum_range_eq_word,Nat.cast_sum]
    rfl
  rw [decreases,increases,card_range] at fee
  refine fee.trans ?_
  have polynomial := div_le_div_of_nonneg_right
    (momentBoundAt_le_budget pos moments (Nat.cast_nonneg (α:=ℝ) shift))
    (Nat.cast_nonneg (α:=ℝ) height)
  unfold middleBudget
  linarith only [polynomial]

#print axioms middle_cost_uniform

end OppermannP2.HalfTerminalFive.SharedBatch
