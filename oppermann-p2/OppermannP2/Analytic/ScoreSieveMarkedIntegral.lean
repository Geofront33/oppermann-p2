module

public import LegendreP2.MainTerm
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace OppermannP2.ScoreSieveMarked

open Real Set
open scoped Interval

noncomputable section

abbrev ordinaryHeight : ℝ := 31 / 250
abbrev grossHeight : ℝ := 11 / 20
abbrev spatialHeight : ℝ := 14 / 29
abbrev richert : ℝ := 263 / 125
abbrev firstSeam : ℝ := 89 / 500
abbrev secondSeam : ℝ := 241 / 580
abbrev lastHeight : ℝ := 125 / 263

def level (t : ℝ) : ℝ := min (grossHeight - t) (2 * (spatialHeight - t)) / ordinaryHeight

/-- The upper-sieve majorant with its common factor removed. -/
def weight (t : ℝ) : ℝ :=
  (1 - richert * t) * (1 + (max 0 (level t - 3)) ^ 2 / 4) / level t

def taper (c t : ℝ) : ℝ := (1 - richert * t) / (c - t)

def firstWeight (t : ℝ) : ℝ :=
  ordinaryHeight * taper grossHeight t +
    (1 - richert * t) * (firstSeam - t) ^ 2 / (4 * ordinaryHeight * (grossHeight - t))

def middleWeight (t : ℝ) : ℝ := ordinaryHeight * taper grossHeight t

def finalWeight (t : ℝ) : ℝ := (ordinaryHeight / 2) * taper spatialHeight t

theorem weight_first {t : ℝ} (ht : t ≤ firstSeam) :
    weight t = firstWeight t := by
  have hmin : grossHeight - t ≤ 2 * (spatialHeight - t) := by
    norm_num at ht ⊢
    linarith
  have hpos : 0 < grossHeight - t := by norm_num at ht ⊢; linarith
  have hmax : 0 ≤ (grossHeight - t) / ordinaryHeight - 3 := by
    norm_num at ht ⊢
    linarith
  rw [weight, level, min_eq_left hmin, max_eq_right hmax]
  unfold firstWeight taper
  norm_num at hpos ⊢
  field_simp
  ring

theorem weight_middle {t : ℝ} (ht : firstSeam ≤ t) (hs : t ≤ secondSeam) :
    weight t = middleWeight t := by
  have hmin : grossHeight - t ≤ 2 * (spatialHeight - t) := by
    norm_num at hs ⊢
    linarith
  have hpos : 0 < grossHeight - t := by norm_num at hs ⊢; linarith
  have hmax : (grossHeight - t) / ordinaryHeight - 3 ≤ 0 := by
    norm_num at ht ⊢
    linarith
  rw [weight, level, min_eq_left hmin, max_eq_left hmax]
  unfold middleWeight taper
  norm_num at hpos ⊢
  field_simp

theorem weight_final {t : ℝ} (ht : secondSeam ≤ t) (hs : t ≤ lastHeight) :
    weight t = finalWeight t := by
  have hmin : 2 * (spatialHeight - t) ≤ grossHeight - t := by
    norm_num at ht ⊢
    linarith
  have hpos : 0 < spatialHeight - t := by norm_num at hs ⊢; linarith
  have hmax : 2 * (spatialHeight - t) / ordinaryHeight - 3 ≤ 0 := by
    norm_num at ht ⊢
    linarith
  rw [weight, level, min_eq_right hmin, max_eq_left hmax]
  unfold finalWeight taper
  norm_num at hpos ⊢
  field_simp
  ring

private def correction (t : ℝ) : ℝ :=
  ((grossHeight - 6 * ordinaryHeight) * (log t - richert * t) -
    (t - richert * t ^ 2 / 2)) / (4 * ordinaryHeight)

private def correctionDensity (t : ℝ) : ℝ :=
  ((grossHeight - 6 * ordinaryHeight) * (t⁻¹ - richert) - (1 - richert * t)) /
    (4 * ordinaryHeight)

private theorem correction_derivative {t : ℝ} (ht : 0 < t) :
    HasDerivAt correction (correctionDensity t) t := by
  have di := hasDerivAt_id t
  have dl := Real.hasDerivAt_log ht.ne'
  have da := (dl.sub (di.const_mul richert)).const_mul (grossHeight - 6 * ordinaryHeight)
  have db := di.sub (((di.pow 2).const_mul richert).div_const 2)
  convert (da.sub db).div_const (4 * ordinaryHeight) using 1
  · rfl
  · simp [correctionDensity]
    ring

private theorem first_weight_integral :
    (∫ t in ordinaryHeight..firstSeam, firstWeight t / t) =
      (13 * ordinaryHeight / 4) * LegendreP2.MainTerm.J grossHeight richert ordinaryHeight firstSeam +
      (correction firstSeam - correction ordinaryHeight) := by
  let j (t : ℝ) := (1 - richert * t) / (t * (grossHeight - t))
  have dom {t : ℝ} (ht : t ∈ uIcc ordinaryHeight firstSeam) :
      0 < t ∧ t < grossHeight := by
    rw [uIcc_of_le (by norm_num : ordinaryHeight ≤ firstSeam)] at ht
    exact ⟨(by norm_num : 0 < ordinaryHeight).trans_le ht.1, ht.2.trans_lt (by norm_num)⟩
  have hj : ContinuousOn j (uIcc ordinaryHeight firstSeam) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
    exact mul_ne_zero (dom ht).1.ne' (sub_ne_zero.mpr (dom ht).2.ne')
  have hc : ContinuousOn correctionDensity (uIcc ordinaryHeight firstSeam) := by
    unfold correctionDensity
    have hinv : ContinuousOn (fun t : ℝ => t⁻¹) (uIcc ordinaryHeight firstSeam) :=
      continuousOn_id.inv₀ fun t ht => (dom ht).1.ne'
    fun_prop
  calc
    _ = ∫ t in ordinaryHeight..firstSeam, (13 * ordinaryHeight / 4) * j t +
        correctionDensity t := by
      apply intervalIntegral.integral_congr
      intro t ht
      have hp := (dom ht).1.ne'
      have hne := sub_ne_zero.mpr (dom ht).2.ne'
      have hne' : (11 : ℝ) - t * 20 ≠ 0 := by
        have hb := (dom ht).2
        norm_num at hb
        exact (show 0 < (11 : ℝ) - t * 20 by linarith).ne'
      unfold firstWeight taper correctionDensity j
      have seam : firstSeam = grossHeight - 3 * ordinaryHeight := by norm_num
      rw [seam]
      field_simp [hp, hne, hne']
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add (hj.const_mul _).intervalIntegrable hc.intervalIntegrable,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun _ ht => correction_derivative (dom ht).1) hc.intervalIntegrable]
      rfl

private theorem middle_weight_integral :
    (∫ t in firstSeam..secondSeam, middleWeight t / t) =
      ordinaryHeight * LegendreP2.MainTerm.J grossHeight richert firstSeam secondSeam := by
  rw [LegendreP2.MainTerm.J, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  unfold middleWeight taper
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem final_weight_integral :
    (∫ t in secondSeam..lastHeight, finalWeight t / t) =
      (ordinaryHeight / 2) * LegendreP2.MainTerm.J spatialHeight richert secondSeam lastHeight := by
  rw [LegendreP2.MainTerm.J, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  unfold finalWeight taper
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

def markedIntegral : ℝ :=
  (∫ t in ordinaryHeight..firstSeam, firstWeight t / t) +
  (∫ t in firstSeam..secondSeam, middleWeight t / t) +
  (∫ t in secondSeam..lastHeight, finalWeight t / t)

private theorem marked_integral_eval :
    markedIntegral =
      (13 * ordinaryHeight / 4) *
        ((log (89 / 62) + (grossHeight * richert - 1) * log (62 / 71)) / grossHeight) +
      (((grossHeight - 6 * ordinaryHeight) *
          (log (89 / 62) - richert * (firstSeam - ordinaryHeight))) -
        ((firstSeam - ordinaryHeight) - richert * (firstSeam ^ 2 - ordinaryHeight ^ 2) / 2)) /
        (4 * ordinaryHeight) +
      ordinaryHeight *
        ((log (6025 / 2581) + (grossHeight * richert - 1) * log (325 / 899)) / grossHeight) +
      (ordinaryHeight / 2) *
        ((log (72500 / 63383) + (spatialHeight * richert - 1) * log (380 / 3419)) / spatialHeight) := by
  rw [markedIntegral, first_weight_integral, middle_weight_integral, final_weight_integral,
    LegendreP2.MainTerm.J_eq (by norm_num) (by norm_num) (by norm_num),
    LegendreP2.MainTerm.J_eq (by norm_num) (by norm_num) (by norm_num),
    LegendreP2.MainTerm.J_eq (by norm_num) (by norm_num) (by norm_num)]
  have hc : correction firstSeam - correction ordinaryHeight =
      ((grossHeight - 6 * ordinaryHeight) *
        (log (firstSeam / ordinaryHeight) - richert * (firstSeam - ordinaryHeight)) -
        (firstSeam - ordinaryHeight - richert * (firstSeam ^ 2 - ordinaryHeight ^ 2) / 2)) /
        (4 * ordinaryHeight) := by
    rw [log_div (by norm_num : firstSeam ≠ 0) (by norm_num : ordinaryHeight ≠ 0)]
    unfold correction
    ring
  rw [hc]
  norm_num

/-- Directed enclosure of the complete marked integral, with no binning of
the three physical score intervals. -/
theorem marked_integral_lt : markedIntegral < 0.24592182 := by
  have h₁ := LegendreP2.MainTerm.log_bounds (89 / 62) 0.361501984686 0.361501984688 20
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have h₂ := LegendreP2.MainTerm.log_bounds (62 / 71) (-0.135545491998) (-0.135545491995) 20
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have h₃ := LegendreP2.MainTerm.log_bounds (6025 / 2581) 0.847740558639 0.847740558642 23
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have h₄ := LegendreP2.MainTerm.log_bounds (325 / 899) (-1.017457852143) (-1.017457852140) 24
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have h₅ := LegendreP2.MainTerm.log_bounds (72500 / 63383) 0.134390875173 0.134390875176 20
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have h₆ := LegendreP2.MainTerm.log_bounds (3040 / 3419) (-0.117490595241) (-0.117490595236) 20
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have he : log (380 / 3419) = log (3040 / 3419) - 3 * log 2 := by
    rw [show (380 / 3419 : ℝ) = (3040 / 3419) / 2 ^ (3 : ℕ) by norm_num,
      log_div (by norm_num) (by norm_num), log_pow]
    norm_num
  push_cast at h₁ h₂ h₃ h₄ h₅ h₆
  rw [marked_integral_eval, he]
  norm_num at *
  linarith only [h₁.1, h₁.2, h₂.2, h₃.2, h₄.2, h₅.2, h₆.2, Real.log_two_gt_d9]

private abbrev scoreRatio : ℝ := 2491 / 2500
private abbrev initialLevel : ℝ := scoreRatio * (grossHeight / ordinaryHeight)
private def harmonicLower (Q : ℝ) : ℝ :=
  0.896 * (1.229498 : ℝ) / initialLevel - Q / scoreRatio

private theorem harmonic_margin_of_bound {c q Q margin : ℝ}
    (hc : 3.562 ≤ c) (hq : q ≤ Q)
    (hpos : 0 ≤ harmonicLower Q) (hm : margin < 3.562 * harmonicLower Q) :
    margin < c * (0.896 * log (initialLevel - 1) / initialLevel - q / scoreRatio) := by
  have hlog := (LegendreP2.MainTerm.log_bounds (21201 / 6200) 1.229498 1.229500 36
    (by norm_num) (by decide +kernel) (by decide +kernel)).1.le
  push_cast at hlog
  have hs : initialLevel - 1 = (21201 / 6200 : ℝ) := by norm_num
  rw [← hs] at hlog
  have hbound : harmonicLower Q ≤ 0.896 * log (initialLevel - 1) / initialLevel - q / scoreRatio := by
    exact sub_le_sub (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog (by norm_num)) (by norm_num))
      (div_le_div_of_nonneg_right hq (by norm_num))
  exact hm.trans_le (mul_le_mul hc hbound hpos (by linarith))

/-- The original marked reciprocal ceiling gives the stated normalized
harmonic margin. -/
theorem harmonic_margin {c q : ℝ} (hc : 3.562 ≤ c) (hq : q ≤ 0.246150) :
    let ratio : ℝ := 2491 / 2500
    let s := ratio * (grossHeight / ordinaryHeight)
    0.0079 < c * (0.896 * log (s - 1) / s - q / ratio) :=
  harmonic_margin_of_bound hc hq (by norm_num [harmonicLower]) (by norm_num [harmonicLower])

/-- Keeping the three analytic band errors instead of rounding the total to
0.246150 gives a larger normalized margin. -/
theorem harmonic_margin_sharp {c q : ℝ} (hc : 3.562 ≤ c) (hq : q ≤ 0.24592282) :
    let ratio : ℝ := 2491 / 2500
    let s := ratio * (grossHeight / ordinaryHeight)
    0.0087 < c * (0.896 * log (s - 1) / s - q / ratio) :=
  harmonic_margin_of_bound hc hq (by norm_num [harmonicLower]) (by norm_num [harmonicLower])

end

end OppermannP2.ScoreSieveMarked
