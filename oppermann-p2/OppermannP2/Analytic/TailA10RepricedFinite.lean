import OppermannP2.Analytic.TailA10Repriced
import OppermannP2.Analytic.TailA10Actual

/-! The repriced main term uses the original physical A6 discrepancy. -/

namespace OppermannP2.TailA8Repriced

open Finset Real LegendreP2 ScoredSieve
open TailEarlyActual (zCut)
open private TailA10Actual.half_mass TailA10Actual.endpoint_cap from OppermannP2.Analytic.TailA10Actual
open scoped Nat

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option exponentiation.threshold 8192

noncomputable section

theorem through_scored_rows_of_main (theta : DyadicPrimeMass.Theta4)
    (first : ∀ {L : ℝ}, 2490≤L → 1782≤TailEarlyRows.cutoffScore L → TailEarlyRows.cutoffScore L≤1787 →
      0.00605<TailA8Upstream.earlyMain L (TailA8Upstream.markedPrimes L)) {cap n : ℕ}
    (rows : ∀ L, 2490≤L → 1782≤TailEarlyRows.cutoffScore L → TailEarlyRows.cutoffScore L≤cap →
      ∃ score, (zCut L)^4≤(2:ℝ)^score ∧ 0.00605<TailA10Upstream.actualMain L score)
    (low : 4952*10^537≤n)
    (upper : ∀ r, TailEarlyRows.cutoffScore (log ((TailModel.ends n r).2:ℝ))≤cap) : HoldsAt n := by
  by_cases before : n < 4990*10^537
  · exact (TailEarlyReference.below_reference_certificate_of_main theta
      first low before).1
  have start : 4990*10^537≤n := le_of_not_gt before
  have hn : 199≤n :=
    ((by decide : 199≤4990*1).trans
      (Nat.mul_le_mul_left 4990 (Nat.one_le_pow 537 10 (by decide)))).trans start
  have height (r : Bool) : 2490≤log ((TailModel.ends n r).2:ℝ) := by
    have nx : (499:ℝ)*10^538≤n := by
      have mul : (499:ℕ)*10^538 = 4990*10^537 := by rw [pow_succ']; omega
      exact_mod_cast (mul.le.trans start)
    have geometry : n^2 ≤ (TailModel.ends n r).2 := by
      have left : n*(n+1) = n^2+n := by ring
      have right : (n+1)^2 = n^2+2*n+1 := by ring
      cases r <;> simp [TailModel.ends,left,right] <;> omega
    exact TailEarlyA6.explicit_start.trans (log_le_log (by positivity)
      ((pow_le_pow_left₀ (by positivity) nx 2).trans (by exact_mod_cast geometry)))
  let V (r : Bool) := Volume.sieveVolume (zCut (log ((TailModel.ends n r).2:ℝ)))
  apply TailModel.holdsAt_of_normalized_hardWeight hn V height
    (fun r => ExplicitPrimeEstimates.tail_density theta (height r))
  intro r
  have geo := TailModel.half_geometry hn r
  have anchor := (TailEarlyRows.score_bounds
    (L:=2490) (by norm_num) (by norm_num)).1
  have mono : Monotone TailEarlyRows.cutoffScore := by
    intro L U order
    unfold TailEarlyRows.cutoffScore
    exact Nat.ceil_mono (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left order (by norm_num)) (log_nonneg (by norm_num)))
  have score := anchor.trans (mono (height r))
  obtain ⟨score,fits,main⟩ := rows _ (height r) score (upper r)
  rw [TailA10Actual.actualMain_eq] at main
  exact TailA10Actual.half_mass theta geo.1 geo.2.1 geo.2.2.le (height r) fits main

theorem through_scored_rows (rh : RiemannHypothesis) (early : EarlyTheta)
    (theta : DyadicPrimeMass.Theta4) (first : Certified 1782 1787) {cap n : ℕ}
    (rows : ∀ L, 2490≤L → 1782≤TailEarlyRows.cutoffScore L → TailEarlyRows.cutoffScore L≤cap →
      ∃ score, (zCut L)^4≤(2:ℝ)^score ∧ 0.00605<TailA10Upstream.actualMain L score)
    (low : 4952*10^537≤n)
    (upper : ∀ r, TailEarlyRows.cutoffScore (log ((TailModel.ends n r).2:ℝ))≤cap) : HoldsAt n :=
  through_scored_rows_of_main theta (fun hL lo hi => earlyMain_from_slab rh early theta first hL lo hi)
    rows low upper

theorem through_height (rh : RiemannHypothesis) (early : EarlyTheta)
    (theta : DyadicPrimeMass.Theta4) (claims : AllSlabs) {n : ℕ} (low : 4952*10^537≤n)
    (upper : ∀ r, log ((TailModel.ends n r).2:ℝ)≤8900) : HoldsAt n := by
  refine through_scored_rows rh early theta claims.early (cap:=6369) ?_ low ?_
  · exact fun _ hL before afterScore => actualMain_from_slabs rh early theta claims hL before afterScore
  · intro r
    have bound : TailEarlyRows.cutoffScore (log ((TailModel.ends n r).2:ℝ))≤6369 := by
      unfold TailEarlyRows.cutoffScore
      apply Nat.ceil_le.mpr
      apply (div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr
      norm_num only [Nat.cast_ofNat]
      linarith only [upper r,log_two_gt_d9]
    exact bound

/-- Both the reference band and every finite A10 cell use only the first
Büthe ψ band, together with the checked Schoenfeld and quartic inputs. -/
theorem explicit_band (rh : RiemannHypothesis) (early : ButheTransfer.PsiBand (5*10^10) 0.81)
    (theta : DyadicPrimeMass.Theta4) (claims : AllSlabs)
    {n : ℕ} (lo : 4952*10^537≤n) (hi : n<4*10^1932) : HoldsAt n := by
  have hn : 199≤n :=
    ((by decide : 199≤4952*1).trans
      (Nat.mul_le_mul_left 4952 (Nat.one_le_pow 537 10 (by decide)))).trans lo
  exact through_height rh (earlyTheta_of_psi early) theta claims lo
    (fun r => TailA10Actual.endpoint_cap hn hi r)

#print axioms through_height
#print axioms explicit_band

end

end OppermannP2.TailA8Repriced
