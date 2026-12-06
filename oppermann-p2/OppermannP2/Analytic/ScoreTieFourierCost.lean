module

public import OppermannP2.Analytic.ScoreTieFourier
public import LegendreP2.ComparisonOddHarmonic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace OppermannP2.ScoreTie

open Finset Real LegendreP2.Comparison.Half
open scoped BigOperators

noncomputable section

private theorem sum_odd_weights (f : ℕ → ℝ) (D : ℕ) :
    (∑ j ∈ range D, if (j + 1) % 2 = 1 then f (j + 1) else 0) =
      ∑ j ∈ range ((D + 1) / 2), f (2 * j + 1) := by
  have pairs (m : ℕ) :
      (∑ j ∈ range (2 * m), if (j + 1) % 2 = 1 then f (j + 1) else 0) =
        ∑ j ∈ range m, f (2 * j + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
      simp only [sum_range_succ, ih, show (2 * m + 1) % 2 = 1 by omega,
        show (2 * m + 1 + 1) % 2 ≠ 1 by omega, ite_true, ite_false, add_zero]
  let m := (D + 1) / 2
  change _ = ∑ j ∈ range m, f (2 * j + 1)
  rcases show D = 2 * m ∨ D + 1 = 2 * m by dsimp [m]; omega with h | h
  · rw [h]
    exact pairs m
  · have hp := pairs m
    rw [← h, sum_range_succ] at hp
    have heven : (D + 1) % 2 ≠ 1 := by omega
    simpa only [ite_eq_right heven, add_zero] using hp

private theorem sum_odds (m : ℕ) :
    (∑ j ∈ range m, (2 * j + 1 : ℝ)) = (m : ℝ) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem midpoint_jump {j : ℕ} (hj : 0 < j) :
    1 / (2 * (j : ℝ) + 1) ≤ (log ((j : ℝ) + 1) - log j) / 2 := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have h := Real.le_log_one_add_of_nonneg (x := 1 / (j : ℝ)) (by positivity)
  rw [show 2 * (1 / (j : ℝ)) / (1 / j + 2) = 2 / (2 * (j : ℝ) + 1) by
    field_simp
    ring, show 1 + 1 / (j : ℝ) = ((j : ℝ) + 1) / j by field_simp,
    log_div (by positivity) hj'.ne'] at h
  rw [show (2 : ℝ) / (2 * j + 1) = 2 * (1 / (2 * j + 1)) by ring] at h
  linarith only [h]

private theorem harmonic_midpoint_partial (m : ℕ) :
    (∑ j ∈ range (8 + m), 1 / (2 * (j : ℝ) + 1)) ≤
      (∑ j ∈ range 8, 1 / (2 * (j : ℝ) + 1)) +
        (log ((8 : ℝ) + m) - log 8) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 8 + (m + 1) = (8 + m) + 1 by omega, sum_range_succ]
    have h := midpoint_jump (j := 8 + m) (by omega)
    push_cast at h ⊢
    rw [← add_assoc] at ⊢
    linarith only [ih, h]

/-- The initial eight odd reciprocals are summed exactly. The remaining
intervals use midpoint comparison for the reciprocal function. -/
theorem odd_harmonic_padded {D : ℕ} (hD : 1000000 ≤ D) :
    (∑ j ∈ range D, oddMass (j + 1)) ≤ log (D : ℝ) / 2 + 0.636 := by
  let m := (D + 1) / 2
  have hm : 8 ≤ m := by dsimp [m]; omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hD' : (1000000 : ℝ) ≤ D := by exact_mod_cast hD
  have hp : (0 : ℝ) < D := by linarith
  have hb : (m : ℝ) ≤ ((D : ℝ) + 1) / 2 := by
    have hb' : 2 * m ≤ D + 1 := by dsimp [m]; omega
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    simpa [mul_comm] using (show (2 : ℝ) * m ≤ (D : ℝ) + 1 by exact_mod_cast hb')
  have hpartial := harmonic_midpoint_partial (m - 8)
  rw [show 8 + (m - 8) = m by omega,
    show (8 : ℝ) + ((m - 8 : ℕ) : ℝ) = m by rw [Nat.cast_sub hm]; push_cast; ring] at hpartial
  have hlog := log_le_log hm' hb
  rw [show ((D : ℝ) + 1) / 2 = ((D : ℝ) / 2) * (1 + 1 / D) by field_simp,
    log_mul (by positivity) (by positivity), log_div hp.ne' (by norm_num)] at hlog
  have hlogerr := Real.log_le_sub_one_of_pos (x := 1 + 1 / (D : ℝ)) (by positivity)
  have herr : 1 / (D : ℝ) ≤ 1 / 1000000 :=
    one_div_le_one_div_of_le (by norm_num) hD'
  have hlog8 : log 8 = 3 * log 2 := by rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, log_pow]; norm_num
  unfold oddMass
  rw [sum_odd_weights (fun j => 1 / (j : ℝ))]
  change (∑ j ∈ range m, 1 / ((2 * j + 1 : ℕ) : ℝ)) ≤ _
  push_cast
  rw [hlog8] at hpartial
  norm_num [Finset.sum_range_succ] at hpartial
  simp only [one_div]
  simp only [one_div] at hlog hlogerr herr
  linarith only [hpartial, hlog, hlogerr, herr, Real.log_two_gt_d9]

private def modeBound (D k : ℕ) : ℝ :=
  oddMass k / π + if k % 2 = 1 then π * k / (14 * (D : ℝ) ^ 2) else 0

private theorem modeBound_nonneg (D k : ℕ) : 0 ≤ modeBound D k := by
  unfold modeBound
  split <;> positivity [oddMass_nonneg k, Real.pi_pos]

private theorem mode_le {D k : ℕ} [NeZero D] (hk : 0 < k) (hle : k ≤ D) :
    ‖coeff D (k : ZMod (2 * D))‖ ≤ modeBound D k := by
  have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hle' : (k : ℝ) ≤ D := by exact_mod_cast hle
  by_cases h : k % 2 = 1
  · rw [modeBound, oddMass, ite_eq_left h, ite_eq_left h,
      odd_coefficient_norm hk hle (Nat.odd_iff.mpr h)]
    let x := π * (k : ℝ) / (2 * D)
    have hx : 0 < x := by dsimp [x]; positivity
    have hup : x ≤ π / 2 := by
      dsimp [x]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hle' Real.pi_pos.le]
    have hpi : π ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have hh := div_le_div_of_nonneg_right (inv_sin_le hx hup hpi)
      (by positivity : 0 ≤ 2 * (D : ℝ))
    change (2 * (D : ℝ) * Real.sin x)⁻¹ ≤ _
    rw [show (2 * (D : ℝ) * Real.sin x)⁻¹ = (Real.sin x)⁻¹ / (2 * D) by ring]
    apply hh.trans_eq
    dsimp only [x]
    field_simp
    ring
  · have he : Even k := Nat.even_iff.mpr (by omega)
    rw [even_zero hk (by omega) he, norm_zero]
    exact modeBound_nonneg D k

private theorem coeff_sum_le_two_modes (D : ℕ) [NeZero D] :
    (∑ j ∈ range (2 * D), ‖coeff D (j : ZMod (2 * D))‖) ≤
      1 / 2 + 2 * ∑ j ∈ range D, modeBound D (j + 1) := by
  let cost (j : ℕ) := ‖coeff D (j : ZMod (2 * D))‖
  have hd := Nat.pos_of_ne_zero (NeZero.ne D)
  have hfirst : (∑ j ∈ range D, cost j) ≤ 1 / 2 + ∑ j ∈ range D, modeBound D (j + 1) := by
    have hp : (∑ j ∈ range (D - 1), cost (j + 1)) ≤
        ∑ j ∈ range (D - 1), modeBound D (j + 1) :=
      sum_le_sum fun j hj => mode_le (by omega) (by have := mem_range.mp hj; omega)
    have hr : (∑ j ∈ range (D - 1), modeBound D (j + 1)) ≤
        ∑ j ∈ range D, modeBound D (j + 1) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => modeBound_nonneg D (i + 1))
    have hz : cost 0 = 1 / 2 := by simp [cost, coeff_zero]
    conv_lhs => rw [show D = (D - 1) + 1 by omega, sum_range_succ']
    change _ + cost 0 ≤ _
    linarith only [hp, hr, hz]
  have hlast : (∑ j ∈ range D, cost (D + j)) ≤ ∑ j ∈ range D, modeBound D (j + 1) := by
    rw [← sum_range_reflect (fun j => cost (D + j)) D]
    apply sum_le_sum
    intro j hj
    have hj := mem_range.mp hj
    have he : ((D + (D - 1 - j) : ℕ) : ZMod (2 * D)) = -((j + 1 : ℕ) : ZMod (2 * D)) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add, show D + (D - 1 - j) + (j + 1) = 2 * D by omega, ZMod.natCast_self]
    change ‖coeff D _‖ ≤ _
    rw [he, reflected]
    exact mode_le (by omega) (by omega)
  change (∑ j ∈ range (2 * D), cost j) ≤ _
  conv_lhs => rw [two_mul, sum_range_add]
  change (∑ j ∈ range D, cost j) + (∑ j ∈ range D, cost (D + j)) ≤ _
  linarith only [hfirst, hlast]

/-- Fourier cost for the half-interval with a common large padding parameter. -/
theorem coefficient_sum_padded (D : ℕ) [NeZero D] (hD : 1000000 ≤ D) :
    (∑ j ∈ range (2 * D), ‖coeff D (j : ZMod (2 * D))‖) ≤ 1.018 + 0.32 * log (D : ℝ) := by
  let m := (D + 1) / 2
  let H := ∑ j ∈ range D, oddMass (j + 1)
  have hD' : (1000000 : ℝ) ≤ D := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < D := by linarith
  have hm : 2 * m ≤ D + 1 := by dsimp [m]; omega
  have hratio : (m : ℝ) / D ≤ 0.500001 := by
    apply (div_le_iff₀ hDpos).mpr
    have hm' : (2 : ℝ) * m ≤ (D : ℝ) + 1 := by exact_mod_cast hm
    linarith only [hm', hD']
  have hsum : (∑ j ∈ range D, modeBound D (j + 1)) =
      H / π + (π / (14 * (D : ℝ) ^ 2)) * (m : ℝ) ^ 2 := by
    simp only [modeBound, sum_add_distrib, ← sum_div, H]
    congr 1
    rw [sum_odd_weights (fun j => π * (j : ℝ) / (14 * (D : ℝ) ^ 2)), ← sum_odds m,
      Finset.mul_sum]
    change (∑ j ∈ range m, π * ((2 * j + 1 : ℕ) : ℝ) / (14 * (D : ℝ) ^ 2)) =
      ∑ j ∈ range m, π / (14 * (D : ℝ) ^ 2) * (2 * (j : ℝ) + 1)
    apply sum_congr rfl
    intro j _
    push_cast
    ring
  have hcorr :
      2 * ((π / (14 * (D : ℝ) ^ 2)) * (m : ℝ) ^ 2) ≤ 0.112501 := by
    rw [show 2 * ((π / (14 * (D : ℝ) ^ 2)) * (m : ℝ) ^ 2) =
      (π / 7) * ((m : ℝ) / D) ^ 2 by ring]
    calc
      _ ≤ (3.15 / 7) * (0.500001 : ℝ) ^ 2 := by
        gcongr
        exact Real.pi_lt_d2.le
      _ ≤ _ := by norm_num
  have hpi : 2 / π ≤ 0.637 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_d2])
  have hH : 0 ≤ H := sum_nonneg fun _ _ => oddMass_nonneg _
  have hweight : 2 * (H / π) ≤ 0.637 * H := by
    rw [show 2 * (H / π) = (2 / π) * H by ring]
    exact mul_le_mul_of_nonneg_right hpi hH
  have hlog : 0 ≤ log (D : ℝ) := log_nonneg (by linarith)
  have hle := coeff_sum_le_two_modes D
  rw [hsum] at hle
  have hh : H ≤ log (D : ℝ) / 2 + 0.636 := odd_harmonic_padded hD
  linarith only [hle, hcorr, hweight, hh, hlog]

/-- Rounding the common group half-order up costs less than the slack in the
comparison estimate used by the score-tie sieve. -/
theorem coefficient_sum_ceiling {y : ℝ} {D : ℕ} [NeZero D]
    (hy : 1000000 ≤ y) (hD : D = ⌈y⌉₊) :
    (∑ j ∈ range (2 * D), ‖coeff D (j : ZMod (2 * D))‖) ≤ 1.02 + 0.32 * log y := by
  have hypos : 0 < y := by linarith
  have hceil : y ≤ D := by rw [hD]; exact Nat.le_ceil y
  have hD' : 1000000 ≤ D := by exact_mod_cast hy.trans hceil
  have hcap : (D : ℝ) ≤ y + 1 := by rw [hD]; exact (Nat.ceil_lt_add_one hypos.le).le
  have hlog := log_le_log (by linarith : (0 : ℝ) < D) hcap
  rw [show y + 1 = y * (1 + 1 / y) by field_simp,
    log_mul hypos.ne' (by positivity)] at hlog
  have hlogerr := Real.log_le_sub_one_of_pos (x := 1 + 1 / y) (by positivity)
  have herr : 1 / y ≤ 1 / 1000000 := one_div_le_one_div_of_le (by norm_num) hy
  linarith only [coefficient_sum_padded D hD', hlog, hlogerr, herr]

end

end OppermannP2.ScoreTie
