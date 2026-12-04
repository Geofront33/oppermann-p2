import OppermannP2.Analytic.TailA10NoPsi
import OppermannP2.Analytic.TailA10RepricedFinite
import OppermannP2.Analytic.CompactThetaVerified
import OppermannP2.Analytic.TailNestedMain
import OppermannP2.Analytic.TailNestedFinal

/-! The finite tail from the integrated A8 recurrence and the original physical A6 bound. -/

namespace OppermannP2.TailA8Repriced.NoFinitePsi

open Real LegendreP2
open private TailA10Actual.endpoint_cap from OppermannP2.Analytic.TailA10Actual

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option exponentiation.threshold 8192

theorem through_height (rh : RiemannHypothesis) (theta : DyadicPrimeMass.Theta4)
    (claims : AllSlabs) {n : ℕ} (low : 4952*10^537≤n)
    (upper : ∀ r, log ((TailModel.ends n r).2:ℝ)≤8900) : HoldsAt n := by
  refine TailA8Repriced.through_scored_rows_of_main theta
    (fun hL lo hi => earlyMain_from_slab rh theta claims.early hL lo hi) (cap:=6369) ?_ low ?_
  · exact fun _ hL before afterScore => actualMain_from_slabs rh theta claims hL before afterScore
  · intro r
    unfold TailEarlyRows.cutoffScore
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr
    norm_num only [Nat.cast_ofNat]
    linarith only [upper r,log_two_gt_d9]

/-- Realize the first six A10 scores on the interval before the reference row. -/
theorem holdsAt_first_of_certificate (first : Certified 1782 1787) {n : ℕ}
    (lo : 4952*10^537≤n) (hi : n<4990*10^537) : HoldsAt n :=
  (TailEarlyReference.below_reference_certificate_of_main CompactThetaCount.theta4
    (fun hL lower upper => earlyMain_from_slab TailPrimeInputsRH.rh CompactThetaCount.theta4
      first hL lower upper) lo hi).1

/-- The finite A10 band uses the exact slab certificates with no further analytic input. -/
theorem explicit_band (claims : AllSlabs) {n : ℕ}
    (lo : 4952*10^537≤n) (hi : n<4*10^1932) : HoldsAt n := by
  have hn : 199≤n :=
    ((by decide : 199≤4952*1).trans
      (Nat.mul_le_mul_left 4952 (Nat.one_le_pow 537 10 (by decide)))).trans lo
  exact through_height TailPrimeInputsRH.rh CompactThetaCount.theta4 claims lo
    (fun r => TailA10Actual.endpoint_cap hn hi r)

/-- An integer endpoint bound gives a uniform real cutoff score for both halves. -/
theorem cutoff_of_integer_upper {n m score power : ℕ} (hn : 199 ≤ n) (upper : n ≤ m)
    (size : (m+1)^2 ≤ (2:ℕ)^power) (fits : 62*power ≤ 125*score) (r : Bool) :
    TailEarlyRows.cutoffScore (log ((TailModel.ends n r).2:ℝ)) ≤ score := by
  have geometry : (TailModel.ends n r).2 ≤ (n+1)^2 := by
    have left : n*(n+1)=n^2+n := by ring
    have right : (n+1)^2=n^2+2*n+1 := by ring
    cases r <;> simp [TailModel.ends,left,right] <;> omega
  have natural : (TailModel.ends n r).2 ≤ (2:ℕ)^power :=
    geometry.trans ((Nat.pow_le_pow_left (Nat.add_le_add_right upper 1) 2).trans size)
  have pos : 0 < (TailModel.ends n r).2 :=
    Nat.zero_lt_of_lt (TailModel.half_geometry hn r).1
  have height : log ((TailModel.ends n r).2:ℝ) ≤ log ((2:ℝ)^power) :=
    log_le_log (Nat.cast_pos.mpr pos) (by exact_mod_cast natural)
  have lp : 0 < log (2:ℝ) := log_pos (by norm_num)
  rw [log_pow] at height
  have bound : (62/125:ℝ)*(power:ℝ) ≤ score := by
    have cast : (62:ℝ)*(power:ℝ) ≤ 125*(score:ℝ) := by exact_mod_cast fits
    linarith only [cast]
  unfold TailEarlyRows.cutoffScore
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ lp).mpr
  have sc := mul_le_mul_of_nonneg_right bound lp.le
  have h := mul_le_mul_of_nonneg_left height (by norm_num : (0:ℝ) ≤ 62/125)
  linarith only [h,sc]

/-- Join the finite table to the unbounded branch once the product ratio is available. -/
theorem full_tail_of_ratio (claims : AllSlabs) (ratio : ExplicitPrimeEstimates.BJSProductRatio)
    {n : ℕ} (low : 4952*10^537≤n) : HoldsAt n := by
  have hn : 199≤n :=
    ((by decide : 199≤4952*1).trans
      (Nat.mul_le_mul_left 4952 (Nat.one_le_pow 537 10 (by decide)))).trans low
  have theta := CompactThetaCount.theta4
  by_cases high : 8900≤NestedConclusion.L n
  · have main := TailNestedMain.square_main_from_ratio theta ratio
      (show (2:ℕ)≤n by omega) high
    have vol : 0≤NestedAssembly.volume n := by
      apply mul_nonneg (by positivity)
      exact (BlockSieve.V_pos (fun _ h => (Nat.mem_primesBelow.mp h).2)).le
    exact TailNestedFinal.unbounded_of_main hn high theta
      ((mul_le_mul_of_nonneg_right (by norm_num) vol).trans main)
  · apply through_height TailPrimeInputsRH.rh theta claims low
    intro r
    have pos : (0:ℝ)<(TailModel.ends n r).2 :=
      Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt (TailModel.half_geometry hn r).1)
    have end_le : (TailModel.ends n r).2≤n^2+2*n := by
      have left : n*(n+1)=n^2+n := by ring
      have right : (n+1)^2=n^2+2*n+1 := by ring
      cases r <;> simp [TailModel.ends,left,right] <;> omega
    exact (log_le_log pos (Nat.cast_le.mpr end_le)).trans (le_of_not_ge high)

#print axioms holdsAt_first_of_certificate
#print axioms explicit_band
#print axioms full_tail_of_ratio

end OppermannP2.TailA8Repriced.NoFinitePsi
