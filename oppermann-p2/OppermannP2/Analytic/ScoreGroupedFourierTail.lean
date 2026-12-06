import OppermannP2.Analytic.ScoreGroupedFourierFinite
import OppermannP2.Analytic.ScoreTieFourierCost
import Batteries.Tactic.OpenPrivate

/-! Analytic bounds on the cyclic modes omitted by the finite width-64 check. -/

namespace OppermannP2.ScoreGroupedFourierTail

set_option maxRecDepth 10000

open Finset Real LegendreP2.Comparison.Half
open private modeBound mode_le from OppermannP2.Analytic.ScoreTieFourierCost

/-- A single Fourier input past the finite cutoff. The other half of the
cycle has the same bound by `reflected`. -/
theorem high_mode {D k : ℕ} [NeZero D] (padding : 1390000 ≤ D)
    (high : 200000 < k) (inside : k ≤ D) :
    ‖coeff D (k : ZMod (2 * D))‖ ≤ (1754 : ℝ) / 10^9 := by
  have hd : (1390000 : ℝ) ≤ D := by exact_mod_cast padding
  have hk : (200000 : ℝ) ≤ k := by exact_mod_cast high.le
  have hi : (k : ℝ) ≤ D := by exact_mod_cast inside
  have dp : (0 : ℝ) < D := by linarith
  have first : (1 : ℝ) / k / π ≤ 1 / (200000 * 3.141592) := by
    rw [div_div]
    apply one_div_le_one_div_of_le (by norm_num)
    gcongr
    exact Real.pi_gt_d6.le
  have second : π * k / (14 * (D : ℝ)^2) ≤ 3.141593 / (14 * 1390000) := calc
    _ ≤ 3.141593 * (D : ℝ) / (14 * (D : ℝ)^2) := by
      gcongr
      exact Real.pi_lt_d6.le
    _ = 3.141593 / (14 * (D : ℝ)) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by gcongr)
  refine (mode_le (by omega) inside).trans ?_
  unfold modeBound oddMass
  split_ifs <;> norm_num at * <;> linarith

/-- The same half-step cost totals at most six in the relevant padding range. -/
theorem ordinary_mass {D : ℕ} [NeZero D] (lower : 1390000 ≤ D) (upper : D ≤ 1600000) :
    (∑ j ∈ range (2 * D), ‖coeff D (j : ZMod (2 * D))‖) ≤ 6 := by
  have hd : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hu : (D : ℝ) ≤ 2^21 := (show (D : ℝ) ≤ 1600000 by exact_mod_cast upper).trans (by norm_num)
  have hlog := log_le_log hd hu
  rw [log_pow] at hlog
  norm_num at hlog
  have h := ScoreTie.coefficient_sum_padded D (by omega)
  linarith only [h, hlog, Real.log_two_lt_d9]

/-- On positive half-cycle modes, both analytic shift envelopes are bounded
by a common reciprocal cap before taking the full-window square. -/
theorem shift_reciprocal {D W k : ℕ} (positive : 0 < k) (inside : k ≤ D)
    (ratio : D ≤ 1105*W) :
    min (1 : ℝ) (W * sin (π*k/(2*D)))⁻¹ ≤ min 1 (1105/(k:ℝ)) := by
  have d : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have w : (0 : ℝ) < W := by exact_mod_cast (show 0 < W by omega)
  have kp : (0 : ℝ) < k := by exact_mod_cast positive
  have hratio : (D : ℝ) ≤ 1105 * W := by exact_mod_cast ratio
  have kD : (k : ℝ) ≤ D := by exact_mod_cast inside
  have angle : π*(k:ℝ)/(2*D) ≤ π/2 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_left kD Real.pi_pos.le]
  have chord := Real.mul_le_sin (by positivity : 0 ≤ π*(k:ℝ)/(2*D)) angle
  rw [show 2 / π * (π*(k:ℝ)/(2*D)) = (k:ℝ)/D by field_simp] at chord
  have hpos : 0 < W * sin (π*(k:ℝ)/(2*D)) := mul_pos w ((div_pos kp d).trans_le chord)
  have hstep : (k:ℝ) / 1105 ≤ W * sin (π*(k:ℝ)/(2*D)) := calc
    _ ≤ W * ((k:ℝ)/D) := by
      apply (div_le_iff₀ (by norm_num)).2
      rw [show W * ((k:ℝ)/D) * 1105 = (1105 * W) * ((k:ℝ)/D) by ring]
      exact (show (k:ℝ) = D * ((k:ℝ)/D) by field_simp).le.trans
        (mul_le_mul_of_nonneg_right hratio (by positivity))
    _ ≤ _ := mul_le_mul_of_nonneg_left chord w.le
  apply min_le_min_left
  rw [show (1105:ℝ)/(k:ℝ) = ((k:ℝ)/1105)⁻¹ by rw [inv_div]]
  exact (inv_le_inv₀ hpos (by positivity)).2 hstep

/-- The distance-zero term has unit mass. Positive terms use the same
reciprocal bound, squared only for the full triangular window. -/
noncomputable def radialShiftCap (tv : Bool) (k : ℕ) : ℝ :=
  if k = 0 then 1 else (min 1 (1105/(k:ℝ)))^(if tv then 1 else 2 : ℕ)

private theorem radial_nonneg (tv : Bool) (k : ℕ) : 0 ≤ radialShiftCap tv k := by
  unfold radialShiftCap
  split <;> positivity

private theorem radial_le_one (tv : Bool) (k : ℕ) : radialShiftCap tv k ≤ 1 := by
  unfold radialShiftCap
  split
  · exact le_rfl
  · apply pow_le_one₀ (by positivity) (min_le_left _ _)

private theorem reciprocal_square_telescope {r x : ℝ} (hx : 0 < x) :
    (r/(x+1))^2 ≤ r^2*(x⁻¹-(x+1)⁻¹) := by
  have id : x⁻¹-(x+1)⁻¹ = (x*(x+1))⁻¹ := by field_simp; ring
  rw [id, div_pow, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by positivity) (by positivity)).2 (by nlinarith))
    (sq_nonneg r)

private theorem reciprocal_log_telescope {r x : ℝ} (hr : 0 ≤ r) (hx : 0 < x) :
    r/(x+1) ≤ r*(log (x+1)-log x) := by
  have hx1 : 0 < x+1 := by positivity
  have h := log_le_sub_one_of_pos (div_pos hx hx1)
  have id : x/(x+1)-1 = -(x+1)⁻¹ := by field_simp; ring
  rw [log_div hx.ne' hx1.ne', id] at h
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (by linarith only [h]) hr

private theorem radial_half_full {D : ℕ} (lower : 1105 ≤ D) :
    (∑ j ∈ range D, radialShiftCap false (j+1)) ≤ 2210 := by
  let n := D-1105
  have splitD : 1105+n = D := by dsimp only [n]; omega
  rw [← splitD, sum_range_add]
  have small : (∑ j ∈ range 1105, radialShiftCap false (j+1)) ≤ 1105 := by
    calc
      _ ≤ ∑ _j ∈ range 1105, (1:ℝ) := sum_le_sum fun j _ => radial_le_one false (j+1)
      _ = _ := by simp
  have large : (∑ j ∈ range n, radialShiftCap false (1105+j+1)) ≤ 1105 := by
    calc
      _ ≤ ∑ j ∈ range n, (1105:ℝ)^2*((1105+j:ℝ)⁻¹-(1105+j+1:ℝ)⁻¹) := by
        apply sum_le_sum
        intro j _
        have hk : ¬ (1105+j+1:ℕ) = 0 := by omega
        simp only [radialShiftCap, hk, ite_false, Bool.false_eq_true, Nat.cast_add, Nat.cast_ofNat,
          Nat.cast_one]
        rw [min_eq_right (by apply (div_le_iff₀ (by positivity)).2; linarith [Nat.cast_nonneg (α:=ℝ) j])]
        exact reciprocal_square_telescope (by positivity)
      _ = (1105:ℝ)^2*((1105:ℝ)⁻¹-(1105+n:ℝ)⁻¹) := by
        rw [← mul_sum]
        congr 1
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, add_assoc] using
          sum_range_sub' (fun j : ℕ => (1105+j:ℝ)⁻¹) n
      _ ≤ _ := by
        have hn : 0 ≤ (1105+n:ℝ)⁻¹ := by positivity
        rw [mul_sub, show (1105:ℝ)^2 * (1105:ℝ)⁻¹ = 1105 by norm_num]
        exact sub_le_self _ (mul_nonneg (sq_nonneg _) hn)
  linarith only [small, large]

private theorem radial_half_tv {D : ℕ} (lower : 1105 ≤ D) (upper : D ≤ 1600000) :
    (∑ j ∈ range D, radialShiftCap true (j+1)) ≤ 1105*(1+7.7) := by
  let n := D-1105
  have splitD : 1105+n = D := by dsimp only [n]; omega
  rw [← splitD, sum_range_add]
  have small : (∑ j ∈ range 1105, radialShiftCap true (j+1)) ≤ 1105 := by
    calc
      _ ≤ ∑ _j ∈ range 1105, (1:ℝ) := sum_le_sum fun j _ => radial_le_one true (j+1)
      _ = _ := by simp
  have large : (∑ j ∈ range n, radialShiftCap true (1105+j+1)) ≤ 1105*7.7 := by
    calc
      _ ≤ ∑ j ∈ range n, (1105:ℝ)*(log (1105+j+1:ℝ)-log (1105+j:ℝ)) := by
        apply sum_le_sum
        intro j _
        have hk : ¬ (1105+j+1:ℕ) = 0 := by omega
        simp only [radialShiftCap, hk, ite_false, ite_true, pow_one, Nat.cast_add, Nat.cast_ofNat,
          Nat.cast_one]
        apply (min_le_right _ _).trans
        exact reciprocal_log_telescope (by norm_num) (by positivity)
      _ = (1105:ℝ)*(log (1105+n:ℝ)-log 1105) := by
        rw [← mul_sum]
        congr 1
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, add_assoc] using
          sum_range_sub (fun j : ℕ => log (1105+j:ℝ)) n
      _ ≤ _ := by
        rw [← log_div (by positivity : (1105+n:ℝ) ≠ 0) (by norm_num)]
        have hnD : (1105+n:ℝ) ≤ 1600000 := by exact_mod_cast splitD.trans_le upper
        have harg : (1105+n:ℝ)/1105 ≤ 2^11 := by
          apply (div_le_iff₀ (by norm_num)).2
          norm_num
          linarith only [hnD]
        have hlog := log_le_log (by positivity) harg
        rw [log_pow] at hlog
        norm_num at hlog
        linarith only [hlog, Real.log_two_lt_d9]
  linarith only [small, large]

/-- The exact cyclic distance can only decrease the duplication of the
positive half-cycle sum, since the antipodal mode occurs once. -/
private theorem radial_cyclic_le (D : ℕ) (hp : 0 < D) (tv : Bool) :
    (∑ j ∈ range (2*D), radialShiftCap tv (min j (2*D-j))) ≤
      1+2*∑ j ∈ range D, radialShiftCap tv (j+1) := by
  let f := radialShiftCap tv
  rw [two_mul D, sum_range_add]
  have a : (∑ j ∈ range D, f (min j (D+D-j))) ≤ 1 + ∑ j ∈ range D, f (j+1) := by
    calc
      _ = ∑ j ∈ range D, f j := by
        apply sum_congr rfl
        intro j hj
        rw [min_eq_left (by have := mem_range.mp hj; omega)]
      _ = (∑ j ∈ range (D-1), f (j+1)) + 1 := by
        rw [show D = (D-1)+1 by omega, sum_range_succ']
        rfl
      _ ≤ _ := by
        have bound := sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le D 1))
          (f:=fun j => f (j+1)) (fun j _ _ => radial_nonneg tv (j+1))
        linarith only [bound]
  have b : (∑ j ∈ range D, f (min (D+j) (D+D-(D+j)))) = ∑ j ∈ range D, f (j+1) := by
    rw [← sum_range_reflect (fun j => f (min (D+j) (D+D-(D+j)))) D]
    exact sum_congr rfl fun j hj => congrArg f (by have := mem_range.mp hj; omega)
  change (∑ j ∈ range D, f (min j (D+D-j))) + (∑ j ∈ range D, f (min (D+j) (D+D-(D+j)))) ≤ _
  linarith only [a, b]

theorem shift_mass {D : ℕ} (lower : 1105 ≤ D) (upper : D ≤ 1600000) (tv : Bool) :
    (∑ j ∈ range (2*D), radialShiftCap tv (min j (2*D-j))) ≤ if tv then 20000 else 4421 := by
  have h := radial_cyclic_le D (by omega) tv
  cases tv
  · have hf := radial_half_full lower
    change _ ≤ (4421:ℝ)
    linarith only [h, hf]
  · have ht := radial_half_tv lower upper
    change _ ≤ (20000:ℝ)
    linarith only [h, ht]

/-- Normalize the fused finite coefficient in the same real units as the tail. -/
theorem finite_real_bound (g : ScoreGroupedFourierArithmetic.OrdinaryCount)
    (band : ScoreGroupedFourierArithmetic.Band) (tv : Bool) :
    (Polynomial.coeff (ScoreGroupedFourierArithmetic.weightedPoly g band tv)
      (ScoreGroupedFourierArithmetic.targetDigit g) : ℝ) / ScoreGroupedFourierFinite.denominator g ≤
      (ScoreGroupedFourierFinite.finiteMicros g tv band : ℝ) / 10^6 := by
  have hpos : 0 < ScoreGroupedFourierFinite.denominator g := by
    unfold ScoreGroupedFourierFinite.denominator ScoreGroupedFourierArithmetic.coefficientScale
      ScoreGroupedFourierArithmetic.shiftScale
    positivity
  apply (div_le_div_iff₀ (by exact_mod_cast hpos) (by norm_num)).2
  exact_mod_cast ScoreGroupedFourierFinite.finiteWeightedBound g band tv

/-- Exact high-frequency charges used with the independently checked
finite polynomial coefficient. The factor two allows the interval gate. -/
def tailNanos (g : ScoreGroupedFourierArithmetic.OrdinaryCount) (tv : Bool) : ℕ :=
  1754 * (2 * ScoreGroupedFourierArithmetic.gateCount g * 6^g.val) * (if tv then 20000 else 4421)

theorem total_price (g : ScoreGroupedFourierArithmetic.OrdinaryCount) (band : ScoreGroupedFourierArithmetic.Band)
    (tv : Bool) (finite tail : ℝ)
    (hf : finite ≤ (ScoreGroupedFourierFinite.finiteMicros g tv band : ℝ) / 10^6)
    (ht : tail ≤ (tailNanos g tv : ℝ) / 10^9) :
    finite + tail ≤ ((1000 * ScoreGroupedFourierFinite.finiteMicros g tv band + tailNanos g tv : ℕ) : ℝ) / 10^9 := by
  push_cast
  linarith only [hf, ht]

end OppermannP2.ScoreGroupedFourierTail
