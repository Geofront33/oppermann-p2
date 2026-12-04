import OppermannP2.HalfTerminalQuadraticRebate800Initial
import OppermannP2.HalfTerminalQuadraticRebate800FeeRoom
import OppermannP2.HalfTerminalQuadraticPackedUnitFile

/-! Checks on the fixed fee envelopes at the unmarked stage. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate800Initial

open LegendreP2
open Rebate800Budget (rowLo rowHi trimAt)
open Rebate800Schedule (State count level recordedStage)
open Rebate800FeeData (fees)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

noncomputable section

def seedHeadCheck (i : Fin 544) : Bool :=
  decide (rawOffer initial (feeAddress (rowLo i) 1600 0) (rowHi i-rowLo i) ≤ (trimAt i*(fees i 1600+667):ℕ))

private theorem seedHeads : (List.finRange 544).all seedHeadCheck=true :=
  checkPackedUnit% "rebate-800 unmarked head, all 544 rows" true

theorem seed_head_bound (i : Fin 544) :
    rawOffer initial (feeAddress (rowLo i) 1600 0) (rowHi i-rowLo i) ≤ (trimAt i*(fees i 1600+667):ℕ) := by
  have accepted : seedHeadCheck i=true := List.all_eq_true.mp seedHeads i (List.mem_finRange i)
  unfold seedHeadCheck at accepted
  exact of_decide_eq_true accepted

theorem head1600 {n A : ℕ} (i : Fin 544) (band : InFiniteScore (rowLo i) (rowHi i) n) :
    ∃ slot offset words,slot≤count ∧ level (recordedStage slot)≤1600 ∧ offset≤512 ∧ State n A (rowLo i) slot words ∧
      rawOffer words (feeAddress (rowLo i) 1600 offset) (rowHi i-rowLo i+offset) ≤ (trimAt i*(fees i 1600+667):ℕ) := by
  obtain ⟨lower,order,upper,span⟩ := Rebate800Budget.row_bounds i
  have large : 2^60≤n := by
    by_contra small
    have upperN : n+1≤(2:ℕ)^60 := by omega
    have power := Nat.pow_le_pow_left upperN 128
    rw [←pow_mul] at power
    have growing : 60*128<rowLo i := by omega
    exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : (1:ℕ)<2) growing)) (band.1.trans power)
  refine ⟨0,0,initial,by decide,by decide,by decide,stage0_sound large (by omega) band,?_⟩
  simpa only [Nat.add_zero] using seed_head_bound i

private def seedTailCheck (j : ℕ) : Bool :=
  decide (rawOffer initial (30287+j) 4 ≤ (Rebate800FeeData.Wide.raw (19721+j):ℤ)) &&
    if j<2851 then decide (rawOffer initial (30287+j) 1 ≤ (Rebate800FeeData.Unit.raw (19852+j):ℤ))
    else true

private theorem seedTails : (List.range 2854).all seedTailCheck=true :=
  checkPackedUnit% "rebate-800 unmarked tails, both widths" true

theorem seed_wide_bound {j : ℕ} (within : j<2854) :
    rawOffer initial (30287+j) 4 ≤ (Rebate800FeeData.Wide.raw (19721+j):ℤ) := by
  have accepted : seedTailCheck j=true := List.all_eq_true.mp seedTails j (List.mem_range.mpr within)
  simp only [seedTailCheck,Bool.and_eq_true,decide_eq_true_eq] at accepted
  exact accepted.1

theorem seed_unit_bound {j : ℕ} (within : j<2851) :
    rawOffer initial (30287+j) 1 ≤ (Rebate800FeeData.Unit.raw (19852+j):ℤ) := by
  have accepted : seedTailCheck j=true := List.all_eq_true.mp seedTails j (List.mem_range.mpr (within.trans (by decide)))
  simp only [seedTailCheck,Bool.and_eq_true,ite_eq_left within,decide_eq_true_eq] at accepted
  exact accepted.2

#print axioms seed_head_bound
#print axioms head1600
#print axioms seed_wide_bound
#print axioms seed_unit_bound

end
end OppermannP2.HalfTerminalQuadratic.Rebate800Initial
