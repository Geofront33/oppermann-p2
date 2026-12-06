module

public import LegendreP2.ComparisonHalfCoefficients

@[expose] public section

namespace OppermannP2.ScoreTie

open Complex Finset Real LegendreP2.Comparison.Half
open scoped BigOperators

noncomputable section

/-- Equality of bounded ranks is the mean of separated unit characters. -/
theorem equality_fourier {D a b : ℕ} [NeZero D] (ha : a < D) (hb : b < D) :
    (∑ j : ZMod D, (D : ℂ)⁻¹ * ZMod.stdAddChar ((a : ZMod D) * j) *
      ZMod.stdAddChar (-(b : ZMod D) * j)) = if a = b then 1 else 0 := by
  have hcast : (a : ZMod D) = (b : ZMod D) ↔ a = b := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact ⟨fun h => h.eq_of_lt_of_lt ha hb, fun h => h ▸ Nat.ModEq.refl _⟩
  simp only [mul_assoc, ← AddChar.map_add_eq_mul, ← add_mul, ← sub_eq_add_neg,
    ← Finset.mul_sum]
  split_ifs with h
  · subst b
    have hd : (D : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne D
    simp [hd]
  · have hz : (a : ZMod D) - (b : ZMod D) ≠ 0 :=
      sub_ne_zero.mpr (fun eq => h (hcast.mp eq))
    have hs : (∑ j : ZMod D, ZMod.stdAddChar (((a : ZMod D) - (b : ZMod D)) * j)) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar D hz)
    rw [hs, mul_zero]

theorem equality_fourier_cost (D : ℕ) [NeZero D] :
    (∑ _ : ZMod D, ‖(D : ℂ)⁻¹‖) = 1 := by
  have hd : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  simp [hd]

/-- A small-angle estimate on the whole positive half-quarter-circle. -/
theorem inv_sin_le {x : ℝ} (hx : 0 < x) (hupper : x ≤ π / 2)
    (hpi : π ^ 2 < 10) :
    (Real.sin x)⁻¹ ≤ x⁻¹ + (2 / 7) * x := by
  have hx₂ : x ^ 2 ≤ 5 / 2 := by
    have hsq := pow_le_pow_left₀ hx.le hupper 2
    nlinarith only [hsq, hpi]
  have hsin := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_pos])
  have hm : 0 ≤ x⁻¹ + (2 / 7) * x := by positivity
  apply (inv_le_iff_one_le_mul₀ hsin).mpr
  calc
    1 ≤ (x⁻¹ + (2 / 7) * x) * (x - x ^ 3 / 6) := by
      have hn : 0 ≤ x ^ 2 * (5 / 42 - x ^ 2 / 21) :=
        mul_nonneg (sq_nonneg x) (by linarith only [hx₂])
      have he : (x⁻¹ + (2 / 7) * x) * (x - x ^ 3 / 6) =
          1 + x ^ 2 * (5 / 42 - x ^ 2 / 21) := by
        field_simp
        ring
      rw [he]
      linarith only [hn]
    _ ≤ (x⁻¹ + (2 / 7) * x) * Real.sin x :=
      mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube hx.le) hm

private theorem coefficient_relation {D : ℕ} [NeZero D] (k : ℕ) :
    coeff D (k : ZMod (2 * D)) * (ZMod.stdAddChar (k : ZMod (2 * D)) - 1) =
      ((-1 : ℂ) ^ k - 1) / (2 * D) := by
  have char_pow (t : ℕ) (j : ZMod (2 * D)) :
      ZMod.stdAddChar ((t : ZMod (2 * D)) * j) = (ZMod.stdAddChar j) ^ t := by
    rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  have hd : (D : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have half : ZMod.stdAddChar (D : ZMod (2 * D)) = (-1 : ℂ) := by
    have hv := ZMod.stdAddChar_coe (N := 2 * D) (D : ℤ)
    push_cast at hv
    rw [hv, show (2 : ℂ) * ↑π * I * D / (2 * D) = ↑π * I by field_simp, exp_pi_mul_I]
  have htop : (ZMod.stdAddChar (k : ZMod (2 * D))) ^ D = (-1 : ℂ) ^ k := by
    rw [← char_pow, mul_comm (D : ZMod (2 * D)) (k : ZMod (2 * D)), char_pow, half]
  unfold coeff
  simp_rw [char_pow]
  rw [div_mul_eq_mul_div, geom_sum_mul, htop]

/-- Exact nonzero odd Fourier coefficient of a padded half-interval. -/
theorem odd_coefficient_norm {D k : ℕ} [NeZero D] (hk : 0 < k) (hupper : k ≤ D)
    (hodd : Odd k) :
    ‖coeff D (k : ZMod (2 * D))‖ = (2 * (D : ℝ) * Real.sin (π * k / (2 * D)))⁻¹ := by
  have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hle : (k : ℝ) ≤ D := by exact_mod_cast hupper
  have harg : π * (k : ℝ) / (2 * D) ≤ π / 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hle Real.pi_pos.le]
  have hsin : 0 < Real.sin (π * k / (2 * D)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hchord : ‖ZMod.stdAddChar (k : ZMod (2 * D)) - 1‖ =
      2 * Real.sin (π * k / (2 * D)) := by
    have hval := ZMod.stdAddChar_coe (N := 2 * D) (k : ℤ)
    push_cast at hval
    rw [hval, show (2 : ℂ) * ↑π * I * k / (2 * D) = I * ↑(π * (k : ℝ) / D) by
      push_cast
      ring, norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
      show π * (k : ℝ) / D / 2 = π * (k : ℝ) / (2 * D) by ring, abs_of_pos (by positivity)]
  have h := congrArg norm (coefficient_relation (D := D) k)
  rw [norm_mul, hchord, hodd.neg_one_pow, norm_div, norm_mul,
    Complex.norm_ofNat, Complex.norm_natCast, show (-1 : ℂ) - 1 = -(2 : ℂ) by norm_num,
    norm_neg, Complex.norm_ofNat] at h
  rw [← one_div]
  apply (eq_div_iff (show 2 * (D : ℝ) * Real.sin (π * k / (2 * D)) ≠ 0 by positivity)).mpr
  have hh := (eq_div_iff (show 2 * (D : ℝ) ≠ 0 by positivity)).mp h
  nlinarith only [hh]

end

end OppermannP2.ScoreTie
