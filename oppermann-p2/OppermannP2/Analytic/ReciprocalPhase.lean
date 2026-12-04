import LegendreP2.DyadicSharpReciprocal
import OppermannP2.DyadicBand

namespace OppermannP2

open scoped BigOperators

/-- The reciprocal exponential-sum estimate (D8), in the normalization
of the half-interval proof. The proof is reused from the Legendre project. -/
theorem reciprocal_phase_bound {T : ℕ} (hT : 0 < T) {C : ℝ} (hC : 0 < C) :
    ‖∑ m ∈ Finset.Ico T (2 * T), LegendreP2.Bilinear.phase (C / (m : ℝ))‖ ≤
      (8 / 3 : ℝ) * ((3 / 2 : ℝ) * Real.sqrt (C / T) + 4 * T / Real.sqrt (C / T)) :=
  LegendreP2.TruncatedDifference.sharp_reciprocal hT hC

theorem reciprocal_phase_abs_bound {T : ℕ} (hT : 0 < T) {C : ℝ} (hC : C ≠ 0) :
    ‖LegendreP2.Bilinear.innerSum T C‖ ≤
      (8 / 3 : ℝ) * ((3 / 2 : ℝ) * Real.sqrt (|C| / T) + 4 * T / Real.sqrt (|C| / T)) := by
  rcases hC.lt_or_gt with hneg | hpos
  · rw [abs_of_neg hneg]
    simpa only [LegendreP2.TruncatedDifference.negative_inner] using
      (LegendreP2.TruncatedDifference.sharp_reciprocal hT (neg_pos.mpr hneg))
  · rw [abs_of_pos hpos]
    exact LegendreP2.TruncatedDifference.sharp_reciprocal hT hpos

/-- On either translated half tent, all phase positions admit the bounds
used in the Fourier rescaling. Here (X=n^2+2n=(n+1)^2-1). -/
theorem halfRadius_phase_position {n A : ℕ} (hn : 1999 ≤ n)
    (hA : A = n ^ 2 ∨ A = n * (n + 1)) {x : ℝ}
    (hlo : (A : ℝ) ≤ x) (hhi : x ≤ (A : ℝ) + 2 * (halfRadius n : ℝ)) :
    Real.sqrt ((n : ℝ) ^ 2 + 2 * n) ≤ x / (halfRadius n : ℝ) ∧
      x / (halfRadius n : ℝ) ≤ (200 / 99 : ℝ) * Real.sqrt ((n : ℝ) ^ 2 + 2 * n) := by
  let X := (n : ℝ) ^ 2 + 2 * n
  let r := (halfRadius n : ℝ)
  change Real.sqrt X ≤ x / r ∧ x / r ≤ (200 / 99 : ℝ) * Real.sqrt X
  have hn' : (1999 : ℝ) ≤ n := by exact_mod_cast hn
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hs : 0 ≤ Real.sqrt X := Real.sqrt_nonneg X
  have hs_sq : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX
  have hn_lo : (n : ℝ) ≤ Real.sqrt X :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity))
  have hn_hi : Real.sqrt X ≤ (n : ℝ) + 1 := by
    apply (Real.sqrt_le_left (by positivity)).2
    dsimp [X]
    linarith only [show ((n : ℝ) + 1) ^ 2 = (n : ℝ) ^ 2 + 2 * n + 1 by ring]
  have hr_lo : (999 : ℝ) * ((n : ℝ) + 1) ≤ 2000 * r := by
    dsimp [r]
    exact_mod_cast halfRadius_lower hn
  have hr_hi : 2 * r ≤ n := by
    have h : 2 * halfRadius n ≤ n := by unfold halfRadius; omega
    dsimp [r]
    exact_mod_cast h
  have hr_pos : 0 < r := by linarith
  have hx_lo : X / 2 ≤ x := by
    have hx : (n : ℝ) ^ 2 ≤ x := by
      rcases hA with rfl | rfl <;> push_cast at hlo
      · exact hlo
      · nlinarith only [hlo, show (0 : ℝ) ≤ n by positivity]
    have hn_sq : 0 ≤ (n : ℝ) * ((n : ℝ) - 2) := by
      exact mul_nonneg (by positivity) (by linarith)
    dsimp [X]
    nlinarith only [hx, hn_sq]
  have hx_hi : x ≤ X := by
    rcases hA with rfl | rfl <;> push_cast at hhi <;> dsimp [X] <;>
      nlinarith only [hhi, hr_hi, show (0 : ℝ) ≤ n by positivity]
  constructor
  · apply (le_div_iff₀ hr_pos).2
    have h := mul_le_mul_of_nonneg_left (show r ≤ Real.sqrt X / 2 by linarith) hs
    nlinarith only [h, hx_lo, hs_sq]
  · apply (div_le_iff₀ hr_pos).2
    have h := mul_le_mul_of_nonneg_left
      (show (99 / 200 : ℝ) * Real.sqrt X ≤ r by linarith) hs
    nlinarith only [h, hx_hi, hs_sq]

/-- The change of Fourier scale enlarges the positive quarter moment by
at most (6/5). Its reciprocal is bounded by the lower phase endpoint. -/
theorem halfRadius_quarter_moments {n A : ℕ} (hn : 1999 ≤ n)
    (hA : A = n ^ 2 ∨ A = n * (n + 1)) {u x : ℝ} (hu : 0 < u)
    (hlo : (A : ℝ) ≤ x) (hhi : x ≤ (A : ℝ) + 2 * (halfRadius n : ℝ)) :
    let S := Real.sqrt ((n : ℝ) ^ 2 + 2 * n)
    let F := u * (x / (halfRadius n : ℝ))
    Real.sqrt (Real.sqrt F) ≤ (6 / 5 : ℝ) * Real.sqrt (Real.sqrt ((100 / 99 : ℝ) * u * S)) ∧
      (Real.sqrt (Real.sqrt F))⁻¹ ≤ (Real.sqrt (Real.sqrt (u * S)))⁻¹ := by
  intro S F
  obtain ⟨lower, upper⟩ := halfRadius_phase_position hn hA hlo hhi
  have hS : 0 < S := Real.sqrt_pos.mpr (by
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    change 0 < (n : ℝ) ^ 2 + 2 * n
    positivity)
  have hloF : u * S ≤ F := mul_le_mul_of_nonneg_left lower hu.le
  have hhiF : F ≤ 2 * ((100 / 99 : ℝ) * u * S) := by
    have hh := mul_le_mul_of_nonneg_left upper hu.le
    change u * (x / (halfRadius n : ℝ)) ≤ _ at ⊢
    change u * (x / (halfRadius n : ℝ)) ≤ u * (200 / 99 * S) at hh
    linarith only [hh]
  have hq : Real.sqrt (Real.sqrt 2) ≤ (6 / 5 : ℝ) := by
    apply (Real.sqrt_le_left (by norm_num)).2
    apply (Real.sqrt_le_left (by norm_num)).2
    norm_num
  constructor
  · refine (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hhiF)).trans ?_
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_mul (Real.sqrt_nonneg 2)]
    exact mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg _)
  · exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hloF))

end OppermannP2
