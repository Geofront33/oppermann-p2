import OppermannP2.Analytic.TailA10Actual
import OppermannP2.Analytic.TailA10All

/-! The finite hard-window theorem with all numerical A10 rows checked. -/

namespace OppermannP2.TailA10Verified

open LegendreP2

set_option maxRecDepth 8192 in
/-- Both half-intervals contain a prime or a product of two distinct
primes on the explicit finite hard-window band. -/
theorem explicit_band {n : ℕ} (theta : DyadicPrimeMass.Theta4)
    (root : ExplicitPrimeEstimates.ThetaRoot)
    (low : 4952*10^537 ≤ n) (high : n < 4*10^1932) : HoldsAt n :=
  TailA10Actual.explicit_of_rows theta root low high
    (fun _ hL lo hi => TailA10Upstream.actualMain_full
      (TailA8Upstream.butheA8_of_thetaRoot root) theta hL lo hi)

/-- The same witness theorem using the natural log bounds of the actual endpoints. -/
theorem through_height {n : ℕ} (theta : DyadicPrimeMass.Theta4)
    (root : ExplicitPrimeEstimates.ThetaRoot) (low : 4952*10^537 ≤ n)
    (high : ∀ r, Real.log ((TailModel.ends n r).2:ℝ) ≤ 8900) : HoldsAt n :=
  TailA10Actual.connected_of_rows theta root low high
    (fun _ hL lo hi => TailA10Upstream.actualMain_full
      (TailA8Upstream.butheA8_of_thetaRoot root) theta hL lo hi)

set_option maxRecDepth 8192 in
/-- Join the two tail branches at the common reference height. The smaller
physical endpoint need not itself reach 8900 in the upper branch. -/
theorem tail_of_unbounded (theta : DyadicPrimeMass.Theta4) (root : ExplicitPrimeEstimates.ThetaRoot)
    (unbounded : ∀ n : ℕ, 4952*10^537 ≤ n →
      8900 ≤ Real.log (((n^2+2*n : ℕ) : ℝ)) → HoldsAt n)
    {n : ℕ} (low : 4952*10^537 ≤ n) : HoldsAt n := by
  by_cases high : 8900 ≤ Real.log (((n^2+2*n : ℕ) : ℝ))
  · exact unbounded n low high
  apply through_height theta root low
  intro r
  have hn : 199 ≤ n := calc
    _ ≤ 4952 * (1 : ℕ) := by decide
    _ ≤ 4952 * 10^537 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by decide))
    _ ≤ _ := low
  have pos : (0 : ℝ) < (TailModel.ends n r).2 :=
    Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt (TailModel.half_geometry hn r).1)
  have end_le : (TailModel.ends n r).2 ≤ n^2+2*n := by
    have left : n*(n+1) = n^2+n := by ring
    have right : (n+1)^2 = n^2+2*n+1 := by ring
    cases r <;> simp [TailModel.ends, left, right] <;> omega
  exact (Real.log_le_log pos (Nat.cast_le.mpr end_le)).trans (le_of_not_ge high)

end OppermannP2.TailA10Verified
