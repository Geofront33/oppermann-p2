import OppermannP2.Analytic.JointDusartTail

/-! On the finite-height range the signed θ error allows a sharper
one-sided integral comparison. -/

namespace OppermannP2.JointDusart

open Real MeasureTheory
open LegendreP2.DusartReduction
open ExplicitPrimeEstimates (ThetaRoot)

noncomputable section

abbrev lowerHeight : ℝ := (2:ℝ)^25

theorem lowerHeight_log : (17:ℝ) ≤ log lowerHeight := by
  rw [show lowerHeight = (2:ℝ)^25 from rfl, log_pow]
  norm_num
  linarith only [log_two_gt_d9]

def nearRadius (x : ℝ) := 2*(sqrt x*log x)⁻¹ - (sqrt x*(log x)^2)⁻¹

private def nearDensity (x : ℝ) :=
  (2*(log x)^2+3*log x-4)/(2*x*sqrt x*(log x)^3)

private theorem near_derivative {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun t => -nearRadius t) (nearDensity x) x := by
  have xp : 0 < x := by linarith
  have sp := sqrt_pos.mpr xp
  have lp := log_pos hx
  have ld := Real.hasDerivAt_log xp.ne'
  have sd := Real.hasDerivAt_sqrt xp.ne'
  have first := ((sd.mul ld).inv (mul_ne_zero sp.ne' lp.ne')).const_mul 2
  have second := (sd.mul (ld.pow 2)).inv (mul_ne_zero sp.ne' (pow_ne_zero _ lp.ne'))
  apply (first.sub second).neg.congr_deriv
  unfold nearDensity
  simp only [Pi.mul_apply, Pi.pow_apply]
  generalize hs : sqrt x = s at *
  generalize hl : log x = l at *
  have hsq : s^2 = x := hs ▸ sq_sqrt xp.le
  rw [← hsq]
  field_simp
  ring

private theorem kernel_sqrt_le {t : ℝ} (tp : 0 < t) (hl : 4 ≤ log t) :
    kernel t * sqrt t ≤ nearDensity t := by
  have lp : 0 < log t := by linarith
  have sp := sqrt_pos.mpr tp
  have sq := sq_sqrt tp.le
  have split : kernel t*sqrt t = (log t+1)/(t*sqrt t*(log t)^2) := by
    unfold kernel
    field_simp
    nlinarith only [sq, congrArg (fun z : ℝ => z*log t) sq]
  rw [split]
  unfold nearDensity
  have widen : (log t+1)/(t*sqrt t*(log t)^2) =
      (2*(log t)^2+2*log t)/(2*t*sqrt t*(log t)^3) := by field_simp
  rw [widen]
  exact div_le_div_of_nonneg_right (by linarith only [hl]) (by positivity)

theorem point_le_nearRadius {x : ℝ} (xp : 0 < x) (hl : 1 ≤ log x) :
    (sqrt x*log x)⁻¹ ≤ nearRadius x := by
  have sp := sqrt_pos.mpr xp
  have lp : 0 < log x := by linarith
  unfold nearRadius
  have compare : (sqrt x*(log x)^2)⁻¹ ≤ (sqrt x*log x)⁻¹ := by
    apply inv_anti₀ (by positivity)
    apply mul_le_mul_of_nonneg_left _ sp.le
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) lp.le]
  linarith only [compare]

/-- Exact sign and refined integral bounds below the tail cutoff. -/
theorem shifted_near_bounds (root : ThetaRoot) {a b : ℝ}
    (ha : lowerHeight ≤ a) (hab : a ≤ b) (hb : b ≤ tailHeight) :
    -(1.95*(nearRadius a-nearRadius b)) ≤ shifted b-shifted a ∧
      shifted b-shifted a ≤ 0 := by
  have a₁ : 1 < a := (by norm_num [lowerHeight] : (1:ℝ) < lowerHeight).trans_le ha
  have aroot : 1427 ≤ a := (by norm_num [lowerHeight] : (1427:ℝ) ≤ lowerHeight).trans ha
  have lg : 17 ≤ log a := lowerHeight_log.trans (log_le_log (by positivity : (0:ℝ) < lowerHeight) ha)
  have density : ContinuousOn nearDensity (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have tp : 0 < t := by linarith only [a₁, ht.1]
    have lp := log_pos (a₁.trans_le ht.1)
    unfold nearDensity
    fun_prop (disch := positivity)
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun t => -nearRadius t) (f':=nearDensity) (a:=a) (b:=b)
    (fun t ht => near_derivative (a₁.trans_le ((Set.uIcc_of_le hab) ▸ ht : t∈Set.Icc a b).1))
    density.intervalIntegrable
  rw [shifted_eq_integral a₁ hab]
  constructor
  · have cmp : (∫ t in a..b, -(kernel t*E t)) ≤ ∫ t in a..b, 1.95*nearDensity t := by
      apply intervalIntegral.integral_mono_on hab (kernel_integrable a₁ hab).neg
        (density.intervalIntegrable.const_mul 1.95)
      intro t ht
      have tp : 0 < t := by linarith only [a₁, ht.1]
      have lp := log_pos (a₁.trans_le ht.1)
      have kp : 0 ≤ kernel t := by unfold kernel; positivity
      have hlog : 4 ≤ log t := (by norm_num : (4:ℝ) ≤ 17).trans
        (lg.trans (log_le_log (by linarith only [a₁]) ht.1))
      calc
        _ ≤ kernel t*(1.95*sqrt t) := by
          change -(kernel t*E t) ≤ _
          rw [← mul_neg]
          exact mul_le_mul_of_nonneg_left (by
            linarith only [(root t (aroot.trans ht.1) (ht.2.trans hb)).1]) kp
        _ = 1.95*(kernel t*sqrt t) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (kernel_sqrt_le tp hlog) (by norm_num)
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, integral] at cmp
    linarith only [cmp]
  · have nonneg : 0 ≤ ∫ t in a..b, -(kernel t*E t) := by
      apply intervalIntegral.integral_nonneg hab
      intro t ht
      have tp : 0 < t := by linarith only [a₁, ht.1]
      have lp := log_pos (a₁.trans_le ht.1)
      have kp : 0 ≤ kernel t := by unfold kernel; positivity
      exact neg_nonneg.mpr
        (mul_nonpos_of_nonneg_of_nonpos kp (root t (aroot.trans ht.1) (ht.2.trans hb)).2)
    rw [intervalIntegral.integral_neg] at nonneg
    linarith only [nonneg]

private theorem near_point_bound (root : ThetaRoot) {x : ℝ} (hx : lowerHeight ≤ x)
    (hi : x ≤ tailHeight) :
    -(1.95*(sqrt x*log x)⁻¹) ≤ g x*E x ∧ g x*E x ≤ 0 := by
  have xp : 0 < x := (by positivity : 0 < lowerHeight).trans_le hx
  have x₁ : 1 < x := (by norm_num [lowerHeight] : (1:ℝ) < lowerHeight).trans_le hx
  have lp := log_pos x₁
  have sp := sqrt_pos.mpr xp
  have gp : 0 ≤ g x := by unfold g; positivity
  have bounds := root x ((by norm_num [lowerHeight] : (1427:ℝ) ≤ lowerHeight).trans hx) hi
  have eqn : g x * (-(1.95*sqrt x)) = -(1.95*(sqrt x*log x)⁻¹) := by
    unfold g
    field_simp
    nlinarith only [sq_sqrt xp.le, congrArg (fun z : ℝ => z*log x) (sq_sqrt xp.le)]
  exact ⟨eqn.ge.trans (mul_le_mul_of_nonneg_left bounds.1 gp), mul_nonpos_of_nonneg_of_nonpos gp bounds.2⟩

theorem near_from_anchor (root : ThetaRoot) {x C : ℝ} (hx : lowerHeight ≤ x)
    (hi : x ≤ tailHeight) (anchor : |shifted tailHeight-C| ≤ tailRadius tailHeight) :
    |D x-C| ≤ 1.95*nearRadius x + tailRadius tailHeight := by
  have xp : 0 < x := (by positivity : 0 < lowerHeight).trans_le hx
  have lg : 17 ≤ log x := lowerHeight_log.trans (log_le_log (by positivity : (0:ℝ) < lowerHeight) hx)
  have first := mul_le_mul_of_nonneg_left
    (point_le_nearRadius xp ((by norm_num : (1:ℝ) ≤ 17).trans lg)) (by norm_num : (0:ℝ) ≤ 1.95)
  have second : 0 ≤ 1.95*nearRadius tailHeight := by
    have bound := point_le_nearRadius (by positivity : 0 < tailHeight)
      ((by norm_num : (1:ℝ) ≤ 43).trans tailHeight_log_lower)
    have pos : 0 ≤ (sqrt tailHeight*log tailHeight)⁻¹ := by
      have lp : 0 < log tailHeight := by linarith only [tailHeight_log_lower]
      positivity
    exact mul_nonneg (by norm_num) (pos.trans bound)
  obtain ⟨ilo, ihi⟩ := shifted_near_bounds root hx hi le_rfl
  obtain ⟨plo, phi⟩ := near_point_bound root hx hi
  obtain ⟨clo, chi⟩ := abs_le.mp anchor
  have identity : D x-C = (shifted x-shifted tailHeight)+(shifted tailHeight-C)+g x*E x := by
    unfold shifted
    ring
  rw [identity]
  have intUpper : shifted x-shifted tailHeight ≤ 1.95*nearRadius x := calc
    _ = -(shifted tailHeight-shifted x) := by ring
    _ ≤ -(-(1.95*(nearRadius x-nearRadius tailHeight))) := neg_le_neg ilo
    _ = 1.95*nearRadius x-1.95*nearRadius tailHeight := by ring
    _ ≤ _ := sub_le_self _ second
  refine abs_le.mpr ⟨?_, ?_⟩
  · calc
      _ = 0 + (-tailRadius tailHeight) + (-(1.95*nearRadius x)) := by ring
      _ ≤ _ := add_le_add (add_le_add (sub_nonneg.mpr (sub_nonpos.mp ihi)) clo)
        ((neg_le_neg first).trans plo)
  · calc
      _ ≤ 1.95*nearRadius x+tailRadius tailHeight+0 := add_le_add (add_le_add intUpper chi) phi
      _ = _ := by simp

end

end OppermannP2.JointDusart
