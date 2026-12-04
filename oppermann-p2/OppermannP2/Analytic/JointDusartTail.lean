import OppermannP2.Analytic.ExplicitPrimeEstimates
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds

/-! Centered reciprocal-prime sums and a square-root tail bound for the
joint sieve's analytic cutpoints. -/

namespace OppermannP2.JointDusart

open Real MeasureTheory Chebyshev
open LegendreP2.DusartReduction

noncomputable section

abbrev tailHeight : ℝ := (10:ℝ)^19

def TailTheta : Prop := ∀ x : ℝ, tailHeight ≤ x →
  |E x| ≤ sqrt x * (log x)^2 / 20

theorem tailHeight_log_lower : (43:ℝ) ≤ log tailHeight := by
  calc
    _ ≤ (63:ℝ)*log 2 := by linarith only [log_two_gt_d9]
    _ = log ((2:ℝ)^63) := (log_pow _ _).symm
    _ ≤ _ := log_le_log (by positivity) (by norm_num [tailHeight])

theorem tailHeight_log_upper : log tailHeight ≤ 45 := by
  calc
    _ ≤ log ((2:ℝ)^64) := log_le_log (by positivity) (by norm_num [tailHeight])
    _ = (64:ℝ)*log 2 := log_pow _ _
    _ ≤ _ := by linarith only [log_two_lt_d9]

private theorem psi_sub_theta_uniform {x : ℝ} (hx : 1 ≤ x) :
    |psi x-theta x| ≤ 16.2*sqrt x := by
  rw [abs_of_nonneg (sub_nonneg.mpr (theta_le_psi x))]
  have cap : log 4+4 ≤ 5.4 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    linarith only [log_two_lt_d9]
  have root {a : ℝ} (ha : a ≤ 1/2) : psi (x^a) ≤ 5.4*sqrt x := by
    have xp : 0 ≤ x := by linarith
    have high := rpow_le_rpow_of_exponent_le hx ha
    rw [← sqrt_eq_rpow] at high
    calc
      _ ≤ (log 4+4)*x^a := psi_le_const_mul_self (rpow_nonneg xp a)
      _ ≤ 5.4*sqrt x :=
        mul_le_mul cap high (rpow_nonneg xp a) (by norm_num)
  linarith only [psi_sub_theta_le_psi_add_psi_add_psi x,
    root (a:=(2:ℝ)⁻¹) (by norm_num), root (a:=(3:ℝ)⁻¹) (by norm_num),
    root (a:=(5:ℝ)⁻¹) (by norm_num)]

/-- The Schoenfeld ψ bound and the explicit prime-power correction give a
square-root tail with coefficient 1/20. -/
theorem tailTheta_of_psi
    (bound : ∀ x : ℝ, tailHeight ≤ x → |psi x-x| ≤ sqrt x*(log x)^2/(8*π)) :
    TailTheta := by
  intro x hx
  have x₁ : 1 ≤ x := (by norm_num [tailHeight] : (1:ℝ) ≤ tailHeight).trans hx
  have xp : 0 < x := by linarith
  have lowerLog : 43 ≤ log x :=
    tailHeight_log_lower.trans (log_le_log (by positivity : (0:ℝ) < tailHeight) hx)
  have squareLog : (43:ℝ)^2 ≤ (log x)^2 := pow_le_pow_left₀ (by norm_num) lowerLog 2
  have piBudget : (25:ℝ) ≤ 8*π := by linarith only [Real.pi_gt_d2]
  have schoenfeld := (bound x hx).trans
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ sqrt x*(log x)^2)
      (by norm_num : (0:ℝ) < 25) piBudget)
  calc
    |E x| = |theta x-x| := rfl
    _ ≤ |theta x-psi x| + |psi x-x| := abs_sub_le _ _ _
    _ = |psi x-theta x| + |psi x-x| := by rw [abs_sub_comm (theta x) (psi x)]
    _ ≤ 16.2*sqrt x + sqrt x*(log x)^2/25 :=
      add_le_add (psi_sub_theta_uniform x₁) schoenfeld
    _ = sqrt x*(16.2+(log x)^2/25) := by ring
    _ ≤ sqrt x*((log x)^2/20) := mul_le_mul_of_nonneg_left (by linarith only [squareLog]) (sqrt_nonneg x)
    _ = sqrt x*(log x)^2/20 := by ring

def shifted (x : ℝ) := D x - g x*E x

theorem shifted_eq_integral {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    shifted b-shifted a = ∫ t in a..b, kernel t*E t := by
  unfold shifted
  linarith only [difference ha hab]

theorem kernel_integrable {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => kernel t*E t) volume a b := by
  have co : ContinuousOn kernel (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have ht₁ := ha.trans_le ht.1
    have hp : 0 < t := by linarith
    have lp := log_pos ht₁
    unfold kernel
    fun_prop (disch := positivity)
  exact (Chebyshev.theta_mono.intervalIntegrable.sub
    (continuous_id.intervalIntegrable a b)).continuousOn_mul co

def tailRadius (x : ℝ) := (log x+3)/(10*sqrt x)

private def tailDensity (x : ℝ) := (log x+1)/(20*x*sqrt x)

private theorem tail_derivative {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => -tailRadius t) (tailDensity x) x := by
  have sp := sqrt_pos.mpr hx
  apply (((Real.hasDerivAt_log hx.ne').add_const 3).div
    ((Real.hasDerivAt_sqrt hx.ne').const_mul 10) (by positivity)).neg.congr_deriv
  unfold tailDensity
  generalize hs : sqrt x = s at *
  generalize hl : log x = l at *
  have hsq : s^2 = x := hs ▸ sq_sqrt hx.le
  rw [← hsq]
  field_simp
  ring

/-- A finite integral version of the absolute tail bound. -/
theorem shifted_tail_bound (tail : TailTheta) {a b : ℝ} (ha : tailHeight ≤ a)
    (hab : a ≤ b) : |shifted b-shifted a| ≤ tailRadius a-tailRadius b := by
  have ha₁ : 1 < a := (by norm_num [tailHeight] : (1:ℝ) < tailHeight).trans_le ha
  have density : ContinuousOn tailDensity (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have tp : 0 < t := by linarith only [ha₁, ht.1]
    unfold tailDensity
    fun_prop (disch := positivity)
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => -tailRadius t) (f' := tailDensity) (a:=a) (b:=b)
    (fun t ht => tail_derivative (by
      rw [Set.uIcc_of_le hab] at ht
      linarith only [ha₁, ht.1])) density.intervalIntegrable
  rw [shifted_eq_integral ha₁ hab]
  calc
    _ ≤ ∫ t in a..b, |kernel t*E t| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ t in a..b, tailDensity t := by
      apply intervalIntegral.integral_mono_on hab (kernel_integrable ha₁ hab).abs density.intervalIntegrable
      intro t ht
      have tp : 0 < t := by linarith only [ha₁, ht.1]
      have lp := log_pos (ha₁.trans_le ht.1)
      have kp : 0 ≤ kernel t := by unfold kernel; positivity
      rw [abs_mul, abs_of_nonneg kp]
      apply (mul_le_mul_of_nonneg_left (tail t (ha.trans ht.1)) kp).trans_eq
      unfold kernel tailDensity
      have sq := sq_sqrt tp.le
      have sp := sqrt_pos.mpr tp
      field_simp
      nlinarith only [sq, congrArg (fun z : ℝ => z*log t) sq]
    _ = _ := by linarith only [integral]

theorem tail_point_bound (tail : TailTheta) {x : ℝ} (hx : tailHeight ≤ x) :
    |g x*E x| ≤ log x/(20*sqrt x) := by
  have x₁ : 1 < x := (by norm_num [tailHeight] : (1:ℝ) < tailHeight).trans_le hx
  have xp : 0 < x := by linarith
  have lp := log_pos x₁
  have sp := sqrt_pos.mpr xp
  have gp : 0 ≤ g x := by unfold g; positivity
  rw [abs_mul, abs_of_nonneg gp]
  apply (mul_le_mul_of_nonneg_left (tail x hx) gp).trans_eq
  unfold g
  field_simp
  nlinarith only [sq_sqrt xp.le, congrArg (fun z : ℝ => z*log x) (sq_sqrt xp.le)]

end

end OppermannP2.JointDusart
