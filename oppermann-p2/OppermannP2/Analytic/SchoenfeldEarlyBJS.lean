import OppermannP2.Analytic.SchoenfeldShortReciprocal
import OppermannP2.Analytic.ButheTransfer
import OppermannP2.Analytic.ExplicitChebyshevButheDirect
import OppermannP2.Analytic.TailNestedMain
import OppermannP2.Analytic.TailNestedFinal

/-! A single finite ψ band supplies the dimension-one product estimate
in the unbounded nested sieve. -/

namespace OppermannP2.SchoenfeldUpstream

open Finset Real Chebyshev MeasureTheory LegendreP2
open DusartReduction ExplicitPrimeEstimates
open private JointDusart.psi_sub_theta_uniform JointDusart.tailDensity JointDusart.tail_derivative
  from OppermannP2.Analytic.JointDusartTail
open private JointDusart.log_pow_div_sqrt from OppermannP2.Analytic.JointDusart
open private psi_bound from OppermannP2.Analytic.SchoenfeldUpstream

noncomputable section

private abbrev cutoff : ℝ := 5*10^10

private theorem cutoff_log_lower : 24 ≤ log cutoff := by
  have l : log ((2:ℝ)^35) ≤ log cutoff := log_le_log (by positivity) (by norm_num)
  rw [log_pow] at l
  norm_num only [Nat.cast_ofNat] at l
  rw [show cutoff=(50000000000:ℝ) by norm_num]
  linarith only [l,log_two_gt_d9]

private theorem cutoff_log_upper : log cutoff ≤ 25 := by
  have l : log cutoff ≤ log ((2:ℝ)^36) := log_le_log (by positivity) (by norm_num)
  rw [log_pow] at l
  norm_num only [Nat.cast_ofNat] at l
  rw [show cutoff=(50000000000:ℝ) by norm_num]
  linarith only [l,log_two_lt_d9]

private theorem theta_directed (rh : RiemannHypothesis) {t : ℝ} (ht : cutoff≤t) :
    -0.07*sqrt t*(log t)^2≤E t ∧ E t≤0.04*sqrt t*(log t)^2 := by
  have t1 : 1≤t := (by norm_num : (1:ℝ)≤cutoff).trans ht
  have lg := cutoff_log_lower.trans (log_le_log (by positivity : 0<cutoff) ht)
  have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤24) lg 2
  have ps := (psi_bound rh ((by norm_num : (2:ℝ)^32≤cutoff).trans ht)).trans
    (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0:ℝ)<25)
      (by linarith only [pi_gt_d2] : (25:ℝ)≤8*π))
  have h := abs_le.mp ps
  have upper : E t≤psi t-t := by unfold E; linarith only [theta_le_psi t]
  have lower : psi t-t - 16.2*sqrt t≤E t := by
    unfold E
    linarith only [(abs_le.mp (JointDusart.psi_sub_theta_uniform t1)).2]
  constructor
  · have cmp : (16.2:ℝ)+(log t)^2/25≤0.07*(log t)^2 := by linarith only [sq]
    nlinarith only [lower,h.1,mul_le_mul_of_nonneg_left cmp (sqrt_nonneg t)]
  · have cmp : sqrt t*(log t)^2/25 = 0.04*sqrt t*(log t)^2 := by ring
    exact upper.trans (h.2.trans_eq cmp)

private theorem endpoint_mul {t c : ℝ} (ht : 1<t) :
    g t*(c*sqrt t*(log t)^2) = c*(log t/sqrt t) := by
  have tp := zero_lt_one.trans ht
  have lp := log_pos ht
  have sp := sqrt_pos.mpr tp
  unfold g
  field_simp
  nlinarith only [sq_sqrt tp.le, congrArg (fun r : ℝ => c*r) (sq_sqrt tp.le)]

/-- A one-sided full-interval reciprocal estimate from the two signed
Schoenfeld bounds. The integral uses the upper sign alone. -/
theorem reciprocal_upper_after_early (rh : RiemannHypothesis) {a b : ℝ}
    (ha : cutoff≤a) (hab : a≤b) : D b-D a≤0.2*(log a/sqrt a) := by
  have a1 := (by norm_num : (1:ℝ)<cutoff).trans_le ha
  have ap := zero_lt_one.trans a1
  have aLog := cutoff_log_lower.trans (log_le_log (by positivity : 0<cutoff) ha)
  have ep (t : ℝ) (ht : a ≤ t) : 0 ≤ g t := by
    have hp := ap.trans_le ht
    have hl := log_pos (a1.trans_le ht)
    unfold g
    positivity
  have logs := JointDusart.log_pow_div_sqrt (k:=1) (by decide) ap
    ((by norm_num : (2:ℝ)*(1:ℕ)≤24).trans aLog) hab
  simp only [pow_one] at logs
  have right : g b*E b≤0.04*(log a/sqrt a) :=
    ((mul_le_mul_of_nonneg_left (theta_directed rh (ha.trans hab)).2 (ep b hab)).trans_eq
      (endpoint_mul (a1.trans_le hab))).trans (mul_le_mul_of_nonneg_left logs (by norm_num))
  have left : -(g a*E a)≤0.07*(log a/sqrt a) := by
    rw [←mul_neg]
    have cmp : -E a≤0.07*sqrt a*(log a)^2 := by linarith only [(theta_directed rh ha).1]
    exact (mul_le_mul_of_nonneg_left cmp (ep a le_rfl)).trans_eq (endpoint_mul a1)
  have density : ContinuousOn JointDusart.tailDensity (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have tp := ap.trans_le ht.1
    unfold JointDusart.tailDensity
    fun_prop (disch := positivity)
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => -JointDusart.tailRadius t) (f' := JointDusart.tailDensity) (a:=a) (b:=b)
    (fun t ht => JointDusart.tail_derivative (ap.trans_le ((Set.uIcc_of_le hab) ▸ ht).1))
      density.intervalIntegrable
  have mass : (∫ t in a..b,kernel t*E t)≤0.8*JointDusart.tailRadius a := calc
    _ ≤ ∫ t in a..b,0.8*JointDusart.tailDensity t := by
      apply intervalIntegral.integral_mono_on hab (JointDusart.kernel_integrable a1 hab)
        (density.intervalIntegrable.const_mul 0.8)
      intro t ht
      have tp := ap.trans_le ht.1
      have lp := log_pos (a1.trans_le ht.1)
      have sp := sqrt_pos.mpr tp
      have kn : 0≤kernel t := by unfold kernel; positivity
      apply (mul_le_mul_of_nonneg_left (theta_directed rh (ha.trans ht.1)).2 kn).trans_eq
      unfold kernel JointDusart.tailDensity
      field_simp
      nlinarith only [sq_sqrt tp.le, congrArg (fun r : ℝ => r*log t) (sq_sqrt tp.le)]
    _ = 0.8*JointDusart.tailRadius a-0.8*JointDusart.tailRadius b := by
      rw [intervalIntegral.integral_const_mul,integral]
      ring
    _ ≤ _ := by
      have hp := ap.trans_le hab
      have ll := log_pos (a1.trans_le hab)
      have br : 0≤JointDusart.tailRadius b := by unfold JointDusart.tailRadius; positivity
      linarith only [br]
  have budget : 0.8*JointDusart.tailRadius a≤0.09*(log a/sqrt a) := by
    unfold JointDusart.tailRadius
    calc
      0.8*((log a+3)/(10*sqrt a)) = (0.08*(log a+3))/sqrt a := by ring
      _ ≤ (0.09*log a)/sqrt a :=
        div_le_div_of_nonneg_right (by linarith only [aLog]) (sqrt_nonneg _)
      _ = _ := by ring
  linarith only [difference a1 hab,right,left,mass,budget]

private theorem tail_budget (rh : RiemannHypothesis) {a b : ℝ} (ha : cutoff≤a) (hab : a≤b) :
    D b-D a≤0.2*25/223600 := by
  have logs := JointDusart.log_pow_div_sqrt (k:=1) (by decide)
    (by positivity : 0<cutoff) ((by norm_num : (2:ℝ)*(1:ℕ)≤24).trans cutoff_log_lower) ha
  simp only [pow_one] at logs
  have root : (223600:ℝ)≤ sqrt cutoff := le_sqrt_of_sq_le (by norm_num)
  calc
    _ ≤ 0.2*(log a/sqrt a) := reciprocal_upper_after_early rh ha hab
    _ ≤ 0.2*(log cutoff/sqrt cutoff) := mul_le_mul_of_nonneg_left logs (by norm_num)
    _ ≤ 0.2*(25/223600) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (div_le_div_of_nonneg_right cutoff_log_upper (sqrt_nonneg _)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) root)
    _ = _ := by ring

private theorem theta_early_signed (early : ButheTransfer.PsiBand cutoff 0.81)
    {x : ℝ} (lo : 1427≤x) (hi : x≤cutoff) : -(1.95*sqrt x)≤E x ∧ E x≤0 := by
  have est : x-theta x≤1.95*sqrt x ∧ 0.05*sqrt x < x-theta x := by
    by_cases small : x≤10000000
    · exact ⟨ExplicitChebyshevButhe.upper_sqrt_direct lo small,
        ExplicitChebyshevButhe.lower_sign_direct (by linarith only [lo]) small⟩
    · exact ButheTransfer.theta_early_of_psi early (by norm_num; exact (le_of_not_ge small)) hi
  unfold E
  exact ⟨by linarith only [est.1], by linarith only [est.2,sqrt_nonneg x]⟩

/-- The actual product estimate used by the unbounded BJS domain, with
only the first finite ψ band. -/
theorem bjsProductRatio_of_early_psi (rh : RiemannHypothesis)
    (early : ButheTransfer.PsiBand (5*10^10) 0.81) : BJSProductRatio := by
  intro P a b ha hab hp
  have exp_lower : (1800:ℝ)^2 < exp 15 := calc
    _ < (2.7182818283:ℝ)^15 := by norm_num
    _ ≤ (exp 1)^15 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _
    _ = _ := by rw [←exp_nat_mul]; norm_num
  have alower := exp_lower.trans_le ha
  have a0 : 0<a := by linarith only [alower]
  have a1 : 1<a := by linarith only [alower]
  have a14 : 1427≤a := by linarith only [alower]
  have aN : ((3000000:ℕ):ℝ)<a := by norm_num; linarith only [alower]
  have alog := (le_log_iff_exp_le a0).mpr ha
  have sa : 1800≤ sqrt a := (le_sqrt (by norm_num) a0.le).mpr alower.le
  have early_bound {c : ℝ} (h : a≤c) (hc : c≤cutoff) : D c-D a≤2/(15*1800) :=
    root_difference_upper_of_local a1 h (by norm_num) alog (by norm_num) sa
      (fun t ht => theta_early_signed early (a14.trans ht.1) (ht.2.trans hc))
  have err : D b-D a≤2/(15*1800)+0.2*25/223600 := by
    rcases le_total a cutoff with aSmall | aLarge
    · rcases le_total b cutoff with bSmall | bLarge
      · linarith only [early_bound hab bSmall]
      · linarith only [early_bound aSmall le_rfl,tail_budget rh le_rfl bLarge]
    · linarith only [tail_budget rh aLarge hab]
  rw [show (1.0001:ℝ) = 1+0.0001 by norm_num]
  refine product_ratio_of_difference P a1 hab (by decide) aN hp (by norm_num) err ?_
  exact (by norm_num : _ ≤ 2*(0.0001:ℝ)/(0.0001+2)).trans
    (Real.le_log_one_add_of_nonneg (by norm_num))

/-- Both half-interval witnesses on the entire unbounded branch, using
only the first finite ψ band and the two separately checked estimates. -/
theorem unbounded_of_early_psi (rh : RiemannHypothesis)
    (early : ButheTransfer.PsiBand (5*10^10) 0.81) (theta : DyadicPrimeMass.Theta4)
    {n : ℕ} (hn : 199≤n) (height : 8900≤NestedConclusion.L n) : HoldsAt n := by
  have main := TailNestedMain.square_main_from_ratio theta (bjsProductRatio_of_early_psi rh early)
    (show (2:ℕ)≤n by omega) height
  have vol : 0≤NestedAssembly.volume n := by
    apply mul_nonneg (by positivity)
    exact (BlockSieve.V_pos (fun _ h => (Nat.mem_primesBelow.mp h).2)).le
  exact TailNestedFinal.unbounded_of_main hn height theta
    ((mul_le_mul_of_nonneg_right (by norm_num) vol).trans main)

#print axioms bjsProductRatio_of_early_psi
#print axioms unbounded_of_early_psi

end

end OppermannP2.SchoenfeldUpstream
