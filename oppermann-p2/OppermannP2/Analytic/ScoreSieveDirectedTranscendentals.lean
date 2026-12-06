import OppermannP2.Analytic.ScoreGroupedFourierEnvelope
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Rat.Floor

/-! Directed rational evaluation of the log and exp primitives in the
regular-density calculation. Range reduction and rounding are verified
before the concrete rational inequality is checked. -/

namespace OppermannP2.ScoreSieveDirectedTranscendentals

open Finset ScoreGroupedFourierArithmetic ScoreGroupedFourierEnvelope

/-- Rational Taylor data computed by the kernel. -/
def expSeries (x : ℚ) (n : ℕ) : ℚ := ∑ j ∈ range n, x^j / j.factorial

def expError (x : ℚ) (n : ℕ) : ℚ := |x|^n * ((n+1:ℚ) / (n.factorial*n))

theorem exp_series_bounds {x : ℚ} (h : |x| ≤ 1) {n : ℕ} (hn : 0 < n) :
    ((expSeries x n-expError x n : ℚ):ℝ) ≤ Real.exp (x:ℝ) ∧
      Real.exp (x:ℝ) ≤ ((expSeries x n+expError x n : ℚ):ℝ) := by
  have hh : |(x:ℝ)| ≤ 1 := by exact_mod_cast h
  have r := abs_sub_le_iff.mp (Real.exp_bound hh hn)
  simp only [Nat.cast_succ] at r
  unfold expSeries expError
  push_cast
  constructor <;> linarith only [r.1, r.2]

/-- Upward quantization without trusting floating point. -/
def rationalCeil (scale : ℕ) (x : ℚ) : ℕ := (⌈(scale:ℚ)*x⌉ : ℤ).toNat

theorem rationalCeil_sound {scale : ℕ} (s : 0 < scale) {x : ℚ} (xn : 0 ≤ x) :
    (x:ℝ) ≤ (rationalCeil scale x:ℝ)/scale := by
  have hs : (0:ℝ) < scale := by exact_mod_cast s
  let z := (scale:ℚ)*x
  have hz : 0 ≤ Int.ceil z := Int.ceil_nonneg (by dsimp only [z]; positivity)
  have cz : (rationalCeil scale x:ℤ) = Int.ceil z := Int.toNat_of_nonneg hz
  have cq : (rationalCeil scale x:ℚ) = (Int.ceil z:ℚ) := by exact_mod_cast cz
  have h : (scale:ℚ)*x ≤ (rationalCeil scale x:ℚ) := by
    rw [cq]
    exact Int.le_ceil z
  apply (le_div_iff₀ hs).2
  rw [mul_comm]
  exact_mod_cast h

/-- The large exponent is formed by repeated outward integer squares,
not by producing a rational with an exponentially growing denominator. -/
def dyadicSquare (scale : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x => let a := dyadicSquare scale k x; roundUp (a*a) scale

theorem dyadicSquare_sound {scale x : ℕ} (s : 0 < scale) {y : ℝ} (yn : 0 ≤ y)
    (h : y ≤ (x:ℝ)/scale) (k : ℕ) :
    y^(2^k:ℕ) ≤ (dyadicSquare scale k x:ℝ)/scale := by
  have sp : (0:ℝ) ≤ scale := Nat.cast_nonneg _
  induction k with
  | zero => simpa only [pow_zero, pow_one, dyadicSquare] using h
  | succ k ih =>
    rw [pow_succ, pow_mul, dyadicSquare]
    refine (pow_le_pow_left₀ (pow_nonneg yn _) ih 2).trans ?_
    have rounded := div_le_div_of_nonneg_right (roundUp_le_cast
      (dyadicSquare scale k x * dyadicSquare scale k x) scale s) sp
    convert rounded using 1
    push_cast
    ring

def expUpper (x : ℚ) (reduce terms scale : ℕ) : ℕ :=
  let y := x/(2^reduce:ℚ)
  dyadicSquare scale reduce (rationalCeil scale (expSeries y terms+expError y terms))

/-- The executable integer output gives a certified bound on `exp x`. -/
theorem expUpper_sound (x : ℚ) (reduce terms scale : ℕ) (termsPos : 0 < terms) (scalePos : 0 < scale)
    (range : |x/(2^reduce:ℚ)| ≤ 1) : Real.exp (x:ℝ) ≤ (expUpper x reduce terms scale : ℝ)/scale := by
  let y := x/(2^reduce:ℚ)
  let cap := expSeries y terms + expError y terms
  have initial : Real.exp (y:ℝ) ≤ (cap:ℝ) := (exp_series_bounds range termsPos).2
  have nonneg : 0 ≤ cap := by exact_mod_cast (Real.exp_pos (y:ℝ)).le.trans initial
  have exactExp : Real.exp (x:ℝ) = Real.exp (y:ℝ)^(2^reduce:ℕ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp only [y]
    push_cast
    field_simp
  rw [exactExp]
  exact dyadicSquare_sound scalePos (Real.exp_pos _).le
    (initial.trans (rationalCeil_sound scalePos nonneg)) reduce

/-- The inverse of a certified upper bound on `exp (-x)` is a lower
bound on `exp x` with the same integer evaluator. -/
theorem expLower_sound (x : ℚ) (reduce terms scale : ℕ) (termsPos : 0 < terms) (scalePos : 0 < scale)
    (range : |(-x)/(2^reduce:ℚ)| ≤ 1) :
    ((expUpper (-x) reduce terms scale:ℝ)/scale)⁻¹ ≤ Real.exp (x:ℝ) := by
  have h := expUpper_sound (-x) reduce terms scale termsPos scalePos range
  rw [Rat.cast_neg, Real.exp_neg] at h
  have hp : 0 < (Real.exp (x:ℝ))⁻¹ := inv_pos.mpr (Real.exp_pos _)
  simpa only [inv_inv] using (inv_le_inv₀ (hp.trans_le h) hp).2 h

/-- The convergent logarithm series for `-log (1-y)`. -/
def logSeries (y : ℚ) (n : ℕ) : ℚ := ∑ j ∈ range n, y^(j+1)/(j+1:ℚ)

def logError (y : ℚ) (n : ℕ) : ℚ := y^(n+1)/(1-y)

theorem log_series_bounds {y : ℚ} (yn : 0 ≤ y) (yb : y < 1) (n : ℕ) :
    ((logSeries y n-logError y n:ℚ):ℝ) ≤ -Real.log (1-(y:ℝ)) ∧
      -Real.log (1-(y:ℝ)) ≤ ((logSeries y n+logError y n:ℚ):ℝ) := by
  have yn' : (0:ℝ) ≤ y := by exact_mod_cast yn
  have yb' : (y:ℝ) < 1 := by exact_mod_cast yb
  have h := Real.abs_log_sub_add_sum_range_le (show |(y:ℝ)| < 1 by rwa [abs_of_nonneg yn']) n
  rw [abs_of_nonneg yn'] at h
  have r := abs_le.mp h
  unfold logSeries logError
  push_cast
  constructor <;> linarith only [r.1, r.2]

/-- The normalization `x / 2^reduce ∈ [1,2]` keeps the series argument
in `[0,1/2]`. The `log 2` contribution uses its certified decimal bounds. -/
def logLower (x : ℚ) (reduce terms : ℕ) : ℚ :=
  let y := 1 - (2^reduce:ℚ)/x
  reduce*0.6931471803 + logSeries y terms-logError y terms

def logUpper (x : ℚ) (reduce terms : ℕ) : ℚ :=
  let y := 1 - (2^reduce:ℚ)/x
  reduce*0.6931471808 + logSeries y terms+logError y terms

theorem log_bounds (x : ℚ) (reduce terms : ℕ) (lo : (2:ℚ)^reduce ≤ x) :
    (logLower x reduce terms:ℝ) ≤ Real.log (x:ℝ) ∧ Real.log (x:ℝ) ≤ logUpper x reduce terms := by
  have p : 0 < x := (by positivity : 0 < (2:ℚ)^reduce).trans_le lo
  let y := 1 - (2^reduce:ℚ)/x
  have yn : 0 ≤ y := sub_nonneg.mpr ((div_le_iff₀ p).2 (by simpa only [one_mul] using lo))
  have yb : y < 1 := sub_lt_self _ (div_pos (by positivity) p)
  have hh := log_series_bounds yn yb terms
  have px : (0:ℝ) < x := by exact_mod_cast p
  have reduction : -Real.log (1-(y:ℝ)) = Real.log (x:ℝ) - (reduce:ℝ)*Real.log 2 := by
    dsimp only [y]
    push_cast
    rw [sub_sub_cancel, Real.log_div (by positivity : (2:ℝ)^reduce ≠ 0) px.ne', Real.log_pow]
    ring
  rw [reduction] at hh
  have l := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) reduce)
  have u := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) reduce)
  change (((reduce:ℚ)*0.6931471803 + logSeries y terms - logError y terms : ℚ):ℝ) ≤ Real.log (x:ℝ) ∧
    Real.log (x:ℝ) ≤ (((reduce:ℚ)*0.6931471808 + logSeries y terms + logError y terms : ℚ):ℝ)
  push_cast at hh ⊢
  constructor <;> linarith only [hh.1, hh.2, l, u]

/-- Reuse one quotient and one ratio along an affine row coordinate. -/
theorem rankin_geometric (constant tilt origin stride : ℝ) (k : ℕ) :
    Real.exp (constant-tilt*(origin+k*stride)) =
      Real.exp (constant-tilt*origin) * (Real.exp (-tilt*stride))^k := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

/-- An enclosing rational input can be used directly in the shared exp evaluator. -/
theorem exp_enclosure_upper {x : ℝ} (u : ℚ) (reduce terms scale : ℕ)
    (h : x ≤ u) (tn : 0 < terms) (sn : 0 < scale) (r : |u/(2^reduce:ℚ)| ≤ 1) :
    Real.exp x ≤ (expUpper u reduce terms scale:ℝ)/scale :=
  (Real.exp_le_exp.mpr h).trans (expUpper_sound u reduce terms scale tn sn r)

/-- An enclosing rational input can be used directly in the shared log evaluator. -/
theorem log_enclosure_upper {x : ℝ} (xp : 0 < x) (u : ℚ) (reduce terms : ℕ)
    (h : x ≤ u) (r : (2:ℚ)^reduce ≤ u) : Real.log x ≤ (logUpper u reduce terms:ℝ) :=
  (Real.log_le_log xp h).trans (log_bounds u reduce terms r).2

set_option maxRecDepth 10000 in
/-- An actual corrected coarse-grid harmonic primitive of the shell computation. -/
theorem first_coarse_harmonic_upper {L : ℝ} (lLow : 1262 ≤ L) :
    Real.log (0.0496/(0.01984-0.0005/L)) + 0.00357 ≤ 0.91988114 := by
  have small : (0.0005:ℝ)/L ≤ 0.0005/1262 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) lLow
  have den : 0 < (0.01984:ℝ)-0.0005/L := by linarith only [small]
  have q : (0.0496:ℝ)/(0.01984-0.0005/L) ≤ (2500051/1000000:ℚ) := calc
    _ ≤ (0.0496:ℝ)/(0.01984-0.0005/1262) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (sub_le_sub_left small _)
    _ ≤ _ := by norm_num
  have h := (log_bounds (2500051/1000000) 1 24 (by decide +kernel)).2
  have hn : logUpper (2500051/1000000) 1 24 ≤ (0.91631114:ℚ) := by decide +kernel
  have out : (logUpper (2500051/1000000) 1 24:ℝ) ≤ ((0.91631114:ℚ):ℝ) := by exact_mod_cast hn
  norm_num at out
  have h := h.trans out
  have qh := Real.log_le_log (div_pos (by norm_num) den) q
  linarith only [h, qh]

set_option maxRecDepth 10000 in
/-- The largest positive expm1 argument used in the shared tilt list. -/
theorem largest_tilt_exp_upper : Real.exp (220*0.124) ≤ 710000000000 := by
  let s : ℕ := 10^18
  have h := expUpper_sound (682/25) 6 20 s (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hn : expUpper (682/25) 6 20 s ≤ 710000000000*s := by decide +kernel
  have hb : ((expUpper (682/25) 6 20 s:ℝ)/s) ≤ 710000000000 := by
    apply (div_le_iff₀ (show (0:ℝ) < s by norm_num [s])).2
    exact_mod_cast hn
  convert h.trans hb using 1
  norm_num

#print axioms expUpper_sound
#print axioms log_bounds
#print axioms first_coarse_harmonic_upper
#print axioms largest_tilt_exp_upper

end OppermannP2.ScoreSieveDirectedTranscendentals
