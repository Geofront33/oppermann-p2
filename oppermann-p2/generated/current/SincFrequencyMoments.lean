import LegendreP2.DyadicFrequencyMoments

namespace OppermannP2.SincFrequencyMoments

open Finset Real

noncomputable section

private def radial (U x : ℝ) : ℝ := min 1 ((U/x)^2)

def weight (U : ℝ) (k : ℤ) : ℝ := min 1 ((U/|(k : ℝ)|)^2)

private theorem radial_nonneg (U x : ℝ) : 0 ≤ radial U x :=
  le_min (by norm_num) (sq_nonneg _)

theorem weight_nonneg (U : ℝ) (k : ℤ) : 0 ≤ weight U k :=
  le_min (by norm_num) (sq_nonneg _)

/-- Over a single sign, absolute value carries a finite signed frequency
set injectively into the positive integers. A bound on every such
positive set therefore costs exactly two over both signs. -/
theorem signed_abs_sum_le_two (F : Finset ℤ) (nonzero : ∀ k ∈ F, k ≠ 0)
    (f : ℕ → ℝ) {B : ℝ}
    (bound : ∀ I : Finset ℕ, (∀ k ∈ I, 0 < k) → (∑ k ∈ I, f k) ≤ B) :
    (∑ k ∈ F, f k.natAbs) ≤ 2*B := by
  let P := F.filter fun k => 0 < k
  let N := F.filter fun k => k < 0
  have posInj : Set.InjOn Int.natAbs (↑P : Set ℤ) := by
    intro k hk l hl h
    have kp := (mem_filter.mp hk).2
    have lp := (mem_filter.mp hl).2
    have cast := congrArg (fun n : ℕ => (n : ℤ)) h
    simpa only [Int.natCast_natAbs, abs_of_pos kp, abs_of_pos lp] using cast
  have negInj : Set.InjOn Int.natAbs (↑N : Set ℤ) := by
    intro k hk l hl h
    have kn := (mem_filter.mp hk).2
    have ln := (mem_filter.mp hl).2
    have cast := congrArg (fun n : ℕ => (n : ℤ)) h
    exact neg_injective (by simpa only [Int.natCast_natAbs, abs_of_neg kn, abs_of_neg ln] using cast)
  have positive (I : Finset ℤ) (sub : I ⊆ F) (k : ℕ) (hk : k ∈ I.image Int.natAbs) : 0 < k := by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hk
    exact Int.natAbs_pos.mpr (nonzero z (sub hz))
  have up := bound (P.image Int.natAbs) (positive P (filter_subset _ _))
  have down := bound (N.image Int.natAbs) (positive N (filter_subset _ _))
  rw [sum_image posInj] at up
  rw [sum_image negInj] at down
  calc
    _ = (∑ k ∈ P, f k.natAbs) + ∑ k ∈ N, f k.natAbs := by
      simp only [P, N, sum_filter, ← sum_add_distrib]
      apply sum_congr rfl
      intro k hk
      rcases lt_or_gt_of_ne (nonzero k hk) with h | h
      · simp [h, not_lt_of_ge h.le]
      · simp [h, not_lt_of_ge h.le]
    _ ≤ _ := (add_le_add up down).trans_eq (by ring)

private theorem cell {U x e : ℝ} (up : 0 < U) (xp : 0 < x) (e0 : 0 ≤ e) :
    radial U x*x^e ≤ U^e*LegendreP2.TentFourier.envelope U 0 (e-2) x := by
  by_cases low : x ≤ U
  · rw [LegendreP2.TentFourier.envelope, ite_eq_left low, rpow_zero, mul_one]
    exact (mul_le_of_le_one_left (rpow_nonneg xp.le _) (min_le_left _ _)).trans
      (rpow_le_rpow xp.le low e0)
  · rw [LegendreP2.TentFourier.envelope, ite_eq_right low,
      rpow_sub (div_pos xp up), div_rpow xp.le up.le, rpow_two]
    calc
      _ ≤ (U/x)^2*x^e := mul_le_mul_of_nonneg_right (min_le_right _ _) (rpow_nonneg xp.le _)
      _ = _ := by
        field_simp [up.ne', xp.ne', (rpow_pos_of_pos up e).ne']

private theorem positive_moment (I : Finset ℕ) {U e : ℝ}
    (up : 0 < U) (e0 : 0 ≤ e) (e1 : e < 1) (nonzero : ∀ k ∈ I, 0 < k) :
    (∑ k ∈ I, (radial U (k : ℝ)*(k : ℝ)^e)) ≤ U^(e+1)*(1+1/(1-e)) := by
  let J := I.image (fun k => k-1)
  have inject : Set.InjOn (fun k => k-1) (↑I : Set ℕ) := by
    intro k hk l hl eq
    have kp := nonzero k hk
    have lp := nonzero l hl
    change k-1 = l-1 at eq
    omega
  have source := LegendreP2.TentFourier.envelope_sum (K := U) (a := 0) (b := e-2)
    up (by norm_num) (by norm_num) (by linarith only [e1])
  have finite := source.1.sum_le_tsum J (fun j _ => by
    unfold LegendreP2.TentFourier.envelope
    split <;> positivity)
  calc
    _ ≤ ∑ k ∈ I, U^e*LegendreP2.TentFourier.envelope U 0 (e-2) (k : ℝ) := by
      apply sum_le_sum
      intro k hk
      exact cell up (by exact_mod_cast nonzero k hk) e0
    _ = U^e*∑ j ∈ J, LegendreP2.TentFourier.envelope U 0 (e-2) ((j+1 : ℕ) : ℝ) := by
      rw [mul_sum, sum_image inject]
      apply sum_congr rfl
      intro k hk
      rw [show k-1+1 = k by have := nonzero k hk; omega]
    _ ≤ U^e*(U*(1/(0+1)-1/(e-2+1))) :=
      mul_le_mul_of_nonneg_left (finite.trans source.2) (rpow_nonneg up.le _)
    _ = _ := by
      rw [rpow_add_one up.ne', show e-2+1 = -(1-e) by ring, div_neg]
      ring

/-- Uniform finite moment for the original two-sided Fourier envelope. -/
theorem signed_moment (F : Finset ℤ) {U e : ℝ} (up : 0 < U) (e0 : 0 ≤ e) (e1 : e < 1)
    (nonzero : ∀ k ∈ F, k ≠ 0) :
    (∑ k ∈ F, (weight U k * |(k : ℝ)|^e)) ≤ 2*(U^(e+1)*(1+1/(1-e))) := by
  have abs_cast (k : ℤ) : (k.natAbs : ℝ) = |(k : ℝ)| := by
    rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
  simpa only [radial, weight, abs_cast] using
    signed_abs_sum_le_two F nonzero (fun k => radial U (k : ℝ)*(k : ℝ)^e)
      (fun I positive => positive_moment I up e0 e1 positive)

theorem signed_zero_moment (F : Finset ℤ) {U : ℝ} (up : 0 < U)
    (nonzero : ∀ k ∈ F, k ≠ 0) :
    (∑ k ∈ F, weight U k) ≤ 4*U := by
  have h := signed_moment (e := 0) F up (by norm_num) (by norm_num) nonzero
  simp only [rpow_zero, mul_one, zero_add, rpow_one, sub_zero, div_one] at h
  exact h.trans_eq (by ring)

theorem signed_half_moment (F : Finset ℤ) {U : ℝ} (up : 0 < U)
    (nonzero : ∀ k ∈ F, k ≠ 0) :
    (∑ k ∈ F, (weight U k * sqrt |(k : ℝ)|)) ≤ 6*(U*sqrt U) := by
  have h := signed_moment (e := 1/2) F up (by norm_num) (by norm_num) nonzero
  rw [rpow_add_one up.ne'] at h
  simp only [← sqrt_eq_rpow] at h
  exact h.trans_eq (by ring)

end

end OppermannP2.SincFrequencyMoments
