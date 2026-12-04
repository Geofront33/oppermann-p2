import OppermannP2.Analytic.AdaptiveD9BandPhysical

/-! A common lower bound on consecutive rough-mass increments gives an
affine gross-receipt bound across the entire parity run. -/

namespace OppermannP2.AdaptiveD9BandPhysical

open HalfTable (scale)

theorem rough_lower_of_steps (rough : ℕ→ℕ) {step last : ℕ}
    (advance : ∀ k < last, rough k+step ≤ rough (k+1)) :
    ∀ k ≤ last, rough 0+k*step ≤ rough k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro live
    rw [Nat.succ_mul,←Nat.add_assoc]
    exact (Nat.add_le_add_right (ih (by omega)) _).trans (advance k (by omega))

theorem gross_cleared_of_steps (rough : ℕ→ℕ) {step last k J Y : ℕ}
    (advance : ∀ i < last, rough i+step ≤ rough (i+1)) (live : k ≤ last)
    (cap : rough k ≤ scale) (yp : 0 < Y) :
    ((rough 0+k*step:ℕ):ℝ)*(3*Y-J:ℕ)-2*Y ≤
      (Y:ℝ)*(rough k*FineD9.initialWord J Y/scale:ℕ) := by
  have first : ((rough 0+k*step:ℕ):ℝ) ≤ (rough k:ℝ) := by
    exact_mod_cast rough_lower_of_steps rough advance k live
  have growth := mul_le_mul_of_nonneg_right first (Nat.cast_nonneg (α:=ℝ) (3*Y-J))
  linarith only [growth,gross_cleared (J:=J) cap yp]

#print axioms gross_cleared_of_steps

end OppermannP2.AdaptiveD9BandPhysical
