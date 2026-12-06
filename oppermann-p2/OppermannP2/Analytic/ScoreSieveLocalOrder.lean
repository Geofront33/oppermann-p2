import OppermannP2.Analytic.ScoreTieMaskTransport
import OppermannP2.Analytic.ScoreSieveKeyCode

/-! The same half-cycle estimates apply to the much smaller key spans
inside a fixed score bin. -/

namespace OppermannP2.ScoreTie

open Finset Real LegendreP2.Comparison LegendreP2.Comparison.Half
open scoped BigOperators
open private sum_odd_weights sum_odds harmonic_midpoint_partial modeBound coeff_sum_le_two_modes
  from OppermannP2.Analytic.ScoreTieFourierCost

noncomputable section

theorem odd_harmonic_local {D : ℕ} (hD : 5000 ≤ D) :
    (∑ j ∈ range D, oddMass (j + 1)) ≤ log (D : ℝ) / 2 + 0.636 := by
  let m := (D + 1) / 2
  have hm : 8 ≤ m := by dsimp [m]; omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hD' : (5000 : ℝ) ≤ D := by exact_mod_cast hD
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
  have herr : 1 / (D : ℝ) ≤ 1 / 5000 :=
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
theorem coefficient_sum_local (D : ℕ) [NeZero D] (hD : 5000 ≤ D) :
    (∑ j ∈ range (2 * D), ‖coeff D (j : ZMod (2 * D))‖) ≤ 1.018 + 0.32 * log (D : ℝ) := by
  let m := (D + 1) / 2
  let H := ∑ j ∈ range D, oddMass (j + 1)
  have hD' : (5000 : ℝ) ≤ D := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < D := by linarith
  have hm : 2 * m ≤ D + 1 := by dsimp [m]; omega
  have hratio : (m : ℝ) / D ≤ 0.5001 := by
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
      2 * ((π / (14 * (D : ℝ) ^ 2)) * (m : ℝ) ^ 2) ≤ 0.112546 := by
    rw [show 2 * ((π / (14 * (D : ℝ) ^ 2)) * (m : ℝ) ^ 2) =
      (π / 7) * ((m : ℝ) / D) ^ 2 by ring]
    calc
      _ ≤ (3.15 / 7) * (0.5001 : ℝ) ^ 2 := by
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
  have hh : H ≤ log (D : ℝ) / 2 + 0.636 := odd_harmonic_local hD
  linarith only [hle, hcorr, hweight, hh, hlog]
theorem transport_less_local {α β : Type*} (A : Finset α) (B : Finset β)
    {K : α → β → ℂ} {S : ℝ} (hK : Bounded A B K S) (hS : 0 ≤ S)
    {D : ℕ} [NeZero D] (hD : 5000 ≤ D)
    (r : α → ℕ) (s : β → ℕ) (hr : ∀ i, r i < D) (hs : ∀ j, s j < D) :
    Bounded A B (fun i j => (if r i < s j then 1 else 0) * K i j)
      ((1.018 + 0.32 * Real.log (D : ℝ)) * S) := by
  have h := transport_separated A B hK (range (2 * D)) (fun t => coeff D (t : ZMod (2 * D)))
    (fun t i => ZMod.stdAddChar (((r i + 1 : ℕ) : ZMod (2 * D)) * (t : ZMod (2 * D))))
    (fun t j => ZMod.stdAddChar (-((s j : ZMod (2 * D)) * (t : ZMod (2 * D)))))
    (fun _ _ => (character_unit _).le) (fun _ _ => (character_unit _).le)
  simp_rw [inversion (hr _) (hs _)] at h
  intro a b ha hb
  exact (h a b ha hb).trans (mul_le_mul_of_nonneg_right (coefficient_sum_local D hD) hS)

#print axioms coefficient_sum_local
#print axioms transport_less_local

end
end OppermannP2.ScoreTie

namespace OppermannP2.ScoreSieveKeyCode

open Real EulerScoreLaw
open Volume (sievePrimes sieveVolume mem_sievePrimes sieveVolume_pos)
open private left_ge_cutoff code_cast from OppermannP2.Analytic.ScoreSieveKeyCode

/-- A fixed prime bin gives both endpoints of a smaller order-key
interval. The upper endpoint uses the Euler volume at the bin ceiling. -/
theorem code_range_in_bin (theta : LegendreP2.DyadicPrimeMass.Theta4)
    {p : ℕ} {terminal : ℕ → ℤ} {z a w : ℝ}
    (prime : p.Prime) (large : 3 ≤ p) (hz : (2 : ℝ)^22 ≤ z) (below : (p : ℝ) < z)
    (mem : (terminal p, w) ∈ law p) (pos : 0 < w)
    (lower : a ≤ delta * (charge p : ℝ)) :
    4 * a / delta ≤ (code terminal p : ℝ) ∧
      (code terminal p : ℝ) < (4 * constant / (delta * 0.56)) * log z := by
  have dp : 0 < delta := by norm_num
  have key : (code terminal p : ℝ) = (charge p : ℝ) + (terminal p : ℝ) := by
    have cast := congrArg (fun k : ℤ => (k : ℝ)) (code_cast mem)
    push_cast at cast
    exact cast
  have cube : 3 * (charge p : ℝ) ≤ (terminal p : ℝ) := by
    exact_mod_cast terminal_support large mem pos
  have first : 4 * a / delta ≤ (charge p : ℝ) + (terminal p : ℝ) := by
    apply (div_le_iff₀ dp).mpr
    have h := mul_le_mul_of_nonneg_right cube dp.le
    linarith only [h, lower]
  let V := sieveVolume z
  have vp : 0 < V := sieveVolume_pos _
  have vl : V ≤ left p := left_ge_cutoff prime below
  have vr : V ≤ right p := vl.trans (left_lt_right prime.pos).le
  have prefixBound : (charge p : ℝ) ≤ constant / delta / V := charge_le_euler_point large vp vr
  have terminalBound : (terminal p : ℝ) < scale / V :=
    (terminal_upper prime.one_lt mem pos).trans_le
      (div_le_div_of_nonneg_left (by norm_num) vp vl)
  have keyBound : (charge p : ℝ) + (terminal p : ℝ) < (4 * constant / delta) / V := by
    exact (add_lt_add_of_le_of_lt prefixBound terminalBound).trans_eq (by unfold scale; ring)
  have vol : (0.56 : ℝ) < V * log z := by
    have h := ExplicitPrimeEstimates.density_set theta hz (sievePrimes z) (fun p hp =>
      ⟨(mem_sievePrimes.mp hp).1, (mem_sievePrimes.mp hp).2.le⟩)
    change (14 / 25 : ℝ) < V * log z at h
    have same : (0.56 : ℝ) = 14 / 25 := by norm_num
    rwa [same]
  have invV : 1 / V ≤ log z / (0.56 : ℝ) := by
    apply (div_le_iff₀ vp).mpr
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 0.56)).mpr
      (by simpa [mul_comm] using vol.le)
  have last : (4 * constant / delta) / V ≤ (4 * constant / (delta * 0.56)) * log z := by
    convert mul_le_mul_of_nonneg_left invV (show 0 ≤ 4 * constant / delta by norm_num) using 1 <;> ring
  rw [key]
  exact ⟨first, keyBound.trans_le last⟩

/-- Translating equal-bin key coordinates preserves exact strict and
tie comparisons. -/
theorem subtract_bin_origin {a b origin : ℕ} (ha : origin ≤ a) (hb : origin ≤ b) :
    (a - origin < b - origin ↔ a < b) ∧ (a - origin = b - origin ↔ a = b) := by omega

#print axioms code_range_in_bin
#print axioms subtract_bin_origin

end OppermannP2.ScoreSieveKeyCode
