import OppermannP2.HalfTerminalQuadraticCenteredCost

/-! Sharpen the negative centered reciprocal error well beyond the splice.
The error at the right endpoint decreases with its height, while the
integral and the left endpoint use the same checked anchor. -/

namespace OppermannP2.HalfTerminalQuadratic

open Finset Real Chebyshev MeasureTheory LegendreP2 LegendreP2.Cutpoints
open LegendreP2.DusartReduction (D E g kernel difference)
open LegendreP2.Elementary (up)
open LegendreP2.FiniteTriangle (up_real)
open SchoenfeldUpstream
open ButheTransfer.ReciprocalBins (Carry jointBase25 jointBase25_point jointBase25_valid
  reciprocal0233_9 reciprocal0233_9_valid)
open private logC sqrtC left_le from OppermannP2.Analytic.SchoenfeldBJSTail
open private areaPrimitive from OppermannP2.Analytic.SchoenfeldGreavesNoPsi
open private integrated_theta_abs radiusDensity right_lower_cap_decreases from
  OppermannP2.Analytic.SchoenfeldShortIntegrated
open private integrated_area_cap from OppermannP2.Analytic.SchoenfeldJointAnchored
open private edge_mono inc_bound from OppermannP2.HalfTerminalQuadraticPrimeCost

set_option Elab.async false
set_option maxRecDepth 15000

private abbrev splice : ℝ := (2:ℝ)^28

private theorem splice_anchor_lower : (-0.0000099:ℝ) ≤ D splice-D ((2:ℝ)^25) := by
  have last : reciprocal0233_9.point = (2:ℕ)^28 := by decide +kernel
  have directed := Carry.absolute_of_endpoint_words (amount:=405504000)
    jointBase25_valid reciprocal0233_9_valid (by decide +kernel) (by decide +kernel)
    (by rw [jointBase25_point]; norm_num) (by rw [last]; norm_num)
    (by decide +kernel) (by decide +kernel)
  rw [jointBase25_point, last] at directed
  push_cast at directed
  have lower := (abs_le.mp directed).1
  norm_num [splice, ExplicitChebyshevButhe.logDen] at lower ⊢
  exact lower

private theorem splice_left_endpoint : (0.0000022:ℝ) ≤ -(g splice*E splice) := by
  have before : splice ≤ (268437139:ℝ) := by norm_num
  have upper := CompactThetaCount.compact0141_3_valid.1.2
  have thetaBound : theta splice ≤ 268423874 :=
    (theta_mono before).trans (upper.trans (by norm_num
      [CompactThetaCount.compact0141_3, ExplicitChebyshevButhe.logDen]))
  rw [show -(g splice*E splice) = (splice-theta splice)/(splice*log splice) by
    unfold E g
    rw [div_eq_mul_inv]
    ring]
  apply (le_div_iff₀ (by have := log_pos (show 1 < splice by norm_num); positivity)).mpr
  calc
    (0.0000022:ℝ)*(splice*log splice) = (0.0000022*splice)*log splice := by ring
    _ ≤ (0.0000022*splice)*19.409 := mul_le_mul_of_nonneg_left logC.2 (by positivity)
    _ ≤ splice-268423874 := by norm_num [splice]
    _ ≤ splice-theta splice := sub_le_sub_left thetaBound _

private theorem splice_kernel_abs {b : ℝ} (hb : splice ≤ b) :
    |∫ t in splice..b,kernel t*E t| ≤ 0.0000135 := by
  have earlier : (2:ℝ)^25 ≤ splice := by norm_num
  have one : 1 < splice := by norm_num
  have logLo : (19.407:ℝ) ≤ log splice := logC.1
  have logHi : log splice ≤ (19.409:ℝ) := logC.2
  have upper := (integrated_theta_abs TailPrimeInputsRH.rh earlier hb).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (integrated_area_cap one hb) (by norm_num : (0:ℝ)≤2.0825)))
  unfold radiusDensity areaPrimitive at upper
  rw [show sqrt splice=16384 from sqrtC] at upper
  have l2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤19.407) logLo 2
  refine upper.trans (add_le_add ?_ ?_ |>.trans (by norm_num :
    (0.11:ℝ)*(1+19.409)/(16384*19.407^2) + 2.0825*(2/(16384*19.407)) ≤ 0.0000135))
  · have first := div_le_div_of_nonneg_right (show (0.11:ℝ)*(1+log splice) ≤ 0.11*(1+19.409) by
      linarith only [logHi]) (by positivity : (0:ℝ)≤16384*(log splice)^2)
    have next := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤0.11*(1+19.409))
      (by norm_num : (0:ℝ)<16384*19.407^2) (mul_le_mul_of_nonneg_left l2 (by norm_num : (0:ℝ)≤16384))
    exact (by convert first.trans next using 1; ring)
  · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num)
      (by norm_num) (mul_le_mul_of_nonneg_left logLo (by norm_num))) (by norm_num)

private theorem far_right_endpoint {b : ℝ} (hb : (2:ℝ)^40 ≤ b) :
    -(g b*E b) ≤ 0.0000012 := by
  have base : (2:ℝ)^25 ≤ (2:ℝ)^40 := by norm_num
  have logBounds : (27:ℝ) ≤ log ((2:ℝ)^40) ∧ log ((2:ℝ)^40) ≤ 28 := by
    rw [log_pow]
    norm_num only [Nat.cast_ofNat]
    exact ⟨by linarith only [log_two_gt_d9], by linarith only [log_two_lt_d9]⟩
  have root : sqrt ((2:ℝ)^40) = 1048576 := by
    rw [show (2:ℝ)^40=(1048576:ℝ)^2 by norm_num, sqrt_sq (by norm_num)]
  have estimate := (left_le TailPrimeInputsRH.rh ((by norm_num : splice ≤ (2:ℝ)^40).trans hb)
    (prime_power_cap TailPrimeInputsRH.rh (base.trans hb))).trans (right_lower_cap_decreases base hb)
  rw [root] at estimate
  have inv := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ)<27) logBounds.1
  refine estimate.trans ((div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left logBounds.2 (by norm_num : (0:ℝ)≤0.04)) inv)
    (by norm_num : (0:ℝ)≤1048576)).trans ?_)
  norm_num

theorem centered_error_lower_far {k : ℕ} (late : 5120 ≤ k) :
    -(1/44000:ℝ) ≤ centeredError k := by
  let b := edge (k:ℕ)
  have hb : (2:ℝ)^40 ≤ b := by
    have start : edge (5120:ℕ) = (2:ℝ)^40 := by
      norm_num [edge, show (5120:ℝ)/128=(40:ℕ) by norm_num, Real.rpow_natCast]
    rw [←start]
    exact edge_mono (by exact_mod_cast late)
  have left : splice ≤ b := (by norm_num : splice ≤ (2:ℝ)^40).trans hb
  have integral := (abs_le.mp (splice_kernel_abs left)).1
  have right := neg_le.mp (far_right_endpoint hb)
  have tail := difference (by norm_num : 1<splice) left
  have pieces : ((-0.0000012:ℝ)+0.0000022)+(-0.0000135) ≤ D b-D splice := by
    rw [tail, sub_eq_add_neg]
    exact add_le_add (add_le_add right splice_left_endpoint) integral
  change -(1/44000:ℝ) ≤ D b-D ((2:ℝ)^25)
  calc
    _ ≤ ((-0.0000012:ℝ)+0.0000022)+(-0.0000135)+(-0.0000099) := by norm_num
    _ ≤ (D b-D splice)+(D splice-D ((2:ℝ)^25)) := add_le_add pieces splice_anchor_lower
    _ = _ := by ring

def centeredLowerDivisor (k : ℕ) : ℕ := if 5120 ≤ k then 44000 else 12001

def centeredFeeWithLower (k current next divisor : ℕ) : ℕ :=
  up (current*incNumerator k) (incDenominator k) +
    up ((current-next)*centeredUpperTicks (k+1)) centeredPrecision +
    up (next-current) divisor

theorem directed_fee_with_lower {k current next divisor : ℕ} (early : 3200 ≤ k)
    (dp : 0 < divisor) (threshold : -(1/(divisor:ℝ)) ≤ centeredError (k+1)) :
    (current:ℝ)*log (1+1/k) + ((current:ℝ)-next)*centeredError (k+1) ≤
      centeredFeeWithLower k current next divisor := by
  have pos : 0 < k := by omega
  have inc := mul_le_mul_of_nonneg_left (inc_bound pos) (Nat.cast_nonneg (α:=ℝ) current)
  have rounded := up_real (current*incNumerator k) (incDenominator k) (by unfold incDenominator; positivity)
  rw [Nat.cast_mul, mul_div_assoc] at rounded
  have rise := up_real ((current-next)*centeredUpperTicks (k+1)) centeredPrecision (by decide)
  rw [Nat.cast_mul, mul_div_assoc] at rise
  have fall := up_real (next-current) divisor dp
  rw [div_eq_mul_one_div] at fall
  have upper := mul_le_mul_of_nonneg_left (centered_error_upper (k:=k+1) (by omega))
    (Nat.cast_nonneg (α:=ℝ) (current-next))
  have lower := mul_le_mul_of_nonneg_left (neg_le.mp threshold) (Nat.cast_nonneg (α:=ℝ) (next-current))
  have splitPrice : ((current:ℝ)-next)*centeredError (k+1) =
      ((current-next:ℕ):ℝ)*centeredError (k+1)+((next-current:ℕ):ℝ)*(-centeredError (k+1)) := by
    rcases le_total current next with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, Nat.cast_sub h]
      ring
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, Nat.cast_sub h]
      ring
  unfold centeredFeeWithLower
  rw [splitPrice, Nat.cast_add, Nat.cast_add]
  linarith only [inc.trans rounded, upper.trans rise, lower.trans fall]

def centeredFeeSharperLower (k current next : ℕ) : ℕ :=
  centeredFeeWithLower k current next (centeredLowerDivisor (k+1))

theorem directed_fee_sharper_lower {k current next : ℕ} (early : 3200 ≤ k) :
    (current:ℝ)*log (1+1/k) + ((current:ℝ)-next)*centeredError (k+1) ≤
      centeredFeeSharperLower k current next := by
  apply directed_fee_with_lower early <;> unfold centeredLowerDivisor
  · split <;> decide
  · split
    · exact centered_error_lower_far (by omega)
    · exact centered_error_lower (by omega)

def sharpenedMarkingWord (Y : ℕ) (f : ℕ → ℕ) : ℕ :=
  let K := Y-3200
  let w := fun i => if i<K then f (3200+i) else 0
  lowWord f+middleWord f+∑ i∈range K,centeredFeeSharperLower (3200+i) (w i) (w (i+1))

theorem sharpened_bank_fee_total {Y : ℕ} (live : 3200≤Y) (f : ℕ → ℕ) :
    (∑ p ∈ (Nat.primesBelow ⌈edge Y⌉₊).filter (fun p=>5793≤p),
      (f (FiniteSieve.smallScore p):ℝ)/p) ≤ sharpenedMarkingWord Y f :=
  bank_fee_total_of_suffix live f
    (centeredSuffix_with (Y-3200) f centeredFeeSharperLower directed_fee_sharper_lower)

#print axioms centered_error_lower_far
#print axioms directed_fee_sharper_lower
#print axioms sharpened_bank_fee_total

end OppermannP2.HalfTerminalQuadratic
