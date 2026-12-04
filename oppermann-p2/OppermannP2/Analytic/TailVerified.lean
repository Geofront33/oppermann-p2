import OppermannP2.Analytic.TailA10Verified
import OppermannP2.Analytic.TailNestedFinal
import OppermannP2.Analytic.TailNestedMain

/-! The finite A10 model and the unbounded nested sieve together cover the
tail, with their prime estimates stated as explicit hypotheses. -/

namespace OppermannP2.TailVerified

open LegendreP2

set_option maxRecDepth 8192 in
private theorem large_n {n : ℕ} (lo : 4952 * 10^537 ≤ n) : 199 ≤ n := calc
  _ ≤ 4952 * (1 : ℕ) := by decide
  _ ≤ 4952 * 10^537 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by decide))
  _ ≤ _ := lo

/-- The only input specific to the unbounded branch is a lower bound on
its nested-sieve main term at the common reference height. -/
theorem holdsAt_of_main
    (theta : DyadicPrimeMass.Theta4) (root : ExplicitPrimeEstimates.ThetaRoot)
    (main : ∀ n : ℕ, 199 ≤ n → 8900 ≤ NestedConclusion.L n →
      0.000118 * NestedAssembly.volume n ≤ NestedAssembly.combine n (NestedAssembly.main n))
    {n : ℕ} (lo : 4952 * 10^537 ≤ n) : HoldsAt n := by
  apply TailA10Verified.tail_of_unbounded theta root _ lo
  intro m hm height
  exact TailNestedFinal.unbounded_of_main (large_n hm) height theta (main m (large_n hm) height)

/-- Both open half-intervals contain a witness for every integer
`n ≥ 4952 * 10^537`, given the three explicit prime estimates. -/
theorem holdsAt_from_dusart {C : ℝ} (hd : Cutpoints.Dusart56 C)
    (theta : DyadicPrimeMass.Theta4) (root : ExplicitPrimeEstimates.ThetaRoot)
    {n : ℕ} (lo : 4952 * 10^537 ≤ n) : HoldsAt n := by
  apply TailA10Verified.tail_of_unbounded theta root _ lo
  intro m hm height
  exact TailNestedFinal.unbounded_of_dusart hd (large_n hm) height theta

/-- The complete large tail uses only the two Chebyshev estimates shared by
the finite and unbounded branches. -/
theorem holdsAt_of_theta (theta : DyadicPrimeMass.Theta4) (root : ExplicitPrimeEstimates.ThetaRoot)
    {n : ℕ} (lo : 4952 * 10^537 ≤ n) : HoldsAt n := by
  apply holdsAt_of_main theta root _ lo
  intro m hm height
  have main := TailNestedMain.square_main_from_theta theta root (show (2:ℕ) ≤ m by omega) height
  have nonnegative : 0 ≤ NestedAssembly.volume m := by
    apply mul_nonneg (by positivity)
    exact (BlockSieve.V_pos (fun _ h => (Nat.mem_primesBelow.mp h).2)).le
  exact (mul_le_mul_of_nonneg_right (by norm_num) nonnegative).trans main

end OppermannP2.TailVerified
