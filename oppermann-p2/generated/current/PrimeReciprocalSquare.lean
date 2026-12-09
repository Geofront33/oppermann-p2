import LegendreP2.DyadicPrimeMass
import Mathlib.NumberTheory.AbelSummation

/-! A prime second moment in a dyadic window with an additional lower
cutoff. The bound uses the log of the cutoff, which can vary by column. -/

namespace OppermannP2.PrimeReciprocalSquare

open Finset MeasureTheory Real
open LegendreP2.DyadicPrimeMass (Theta4)
open scoped Classical

noncomputable section

private def intervalPrimes (a b : ℝ) : Finset ℕ :=
  (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime

private theorem partial_summation {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∑ p ∈ intervalPrimes a b, log (p : ℝ)/(p : ℝ)^2) =
      Chebyshev.theta b/b^2-Chebyshev.theta a/a^2+2*(∫ t in a..b, Chebyshev.theta t/t^3) := by
  let weight (p : ℕ) : ℝ := if p.Prime then log (p : ℝ) else 0
  have derivAt (t : ℝ) (ht : t ∈ Set.Icc a b) :
      HasDerivAt (fun x : ℝ => (x^2)⁻¹) (-2*(t^3)⁻¹) t := by
    have tn := (ha.trans_le ht.1).ne'
    have h := ((hasDerivAt_id t).pow 2).inv (pow_ne_zero 2 tn)
    convert h using 1
    · rfl
    · norm_num [Pi.pow_apply]
      field_simp
  have derivative (t : ℝ) (ht : t ∈ Set.Icc a b) :
      deriv (fun x : ℝ => (x^2)⁻¹) t = -2*(t^3)⁻¹ :=
    (derivAt t ht).deriv
  have integrable : IntegrableOn (deriv (fun x : ℝ => (x^2)⁻¹)) (Set.Icc a b) := by
    apply ContinuousOn.integrableOn_Icc
    refine ContinuousOn.congr ?_ derivative
    intro t ht
    have tn := (ha.trans_le ht.1).ne'
    exact (continuousAt_const.mul ((continuousAt_id.pow 3).inv₀ (pow_ne_zero _ tn))).continuousWithinAt
  have abel := sum_mul_eq_sub_sub_integral_mul weight (f:=fun x : ℝ => (x^2)⁻¹) ha.le hab
    (fun t ht => (derivAt t ht).differentiableAt) integrable
  have prefixSum (x : ℝ) : (∑ p ∈ Icc 0 ⌊x⌋₊,weight p) = Chebyshev.theta x := by
    rw [Chebyshev.theta_eq_sum_Icc,sum_filter]
  have lhs : (∑ p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, ((p:ℝ)^2)⁻¹*weight p) =
      ∑ p ∈ intervalPrimes a b, log (p : ℝ)/(p : ℝ)^2 := by
    unfold intervalPrimes
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases prime : p.Prime <;> simp [weight,prime,div_eq_mul_inv,mul_comm]
  simp_rw [prefixSum] at abel
  rw [lhs,← intervalIntegral.integral_of_le hab] at abel
  have integralEq : (∫ t in a..b, deriv (fun x : ℝ => (x^2)⁻¹) t * Chebyshev.theta t) =
      -2*(∫ t in a..b, Chebyshev.theta t/t^3) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr ?_
    intro t ht
    change deriv (fun x : ℝ => (x^2)⁻¹) t * Chebyshev.theta t = -2*(Chebyshev.theta t/t^3)
    rw [derivative t (Set.uIcc_of_le hab ▸ ht)]
    ring
  rw [integralEq] at abel
  rw [abel]
  ring

private theorem theta_relative (theta : Theta4) {t : ℝ} (hp : 0 < t) (hlog : 100 ≤ log t) :
    (1-0.000002)*t ≤ Chebyshev.theta t ∧ Chebyshev.theta t ≤ (1+0.000002)*t := by
  have ht : 2 ≤ t := by
    apply le_of_not_gt
    intro h
    have := log_le_log hp h.le
    linarith only [this,hlog,log_two_lt_d9]
  have h : (151.3:ℝ)/log t^4 ≤ 0.000002 := by
    refine (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) hlog 4)).trans ?_
    norm_num
  have bound : |Chebyshev.theta t-t| ≤ 0.000002*t := (theta t ht).trans (by
    rw [mul_comm (151.3:ℝ), mul_div_assoc, mul_comm (0.000002:ℝ)]
    exact mul_le_mul_of_nonneg_left h hp.le)
  obtain ⟨low,high⟩ := abs_le.mp bound
  constructor <;> linarith only [low,high]

private theorem open_interval_upper (theta : Theta4) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hlog : 100 ≤ log a) :
    (∑ p ∈ intervalPrimes a b, log (p : ℝ)/(p : ℝ)^2) ≤
      (1+0.000006)/a-1/b := by
  have hb := ha.trans_le hab
  have endpointA := div_le_div_of_nonneg_right (theta_relative theta ha hlog).1 (sq_nonneg a)
  have endpointB := div_le_div_of_nonneg_right
    (theta_relative theta hb (hlog.trans (log_le_log ha hab))).2 (sq_nonneg b)
  have kernel (t : ℝ) (ht : t ∈ Set.uIcc a b) : ContinuousAt (fun x : ℝ => (x^3)⁻¹) t :=
    (continuousAt_id.pow 3).inv₀ (pow_ne_zero _ (ha.trans_le (Set.uIcc_of_le hab ▸ ht).1).ne')
  have integralA : IntervalIntegrable (fun t : ℝ => Chebyshev.theta t/t^3) volume a b := by
    have base : IntervalIntegrable Chebyshev.theta volume a b := Chebyshev.theta_mono.intervalIntegrable
    simpa only [div_eq_mul_inv,mul_comm] using
      base.continuousOn_mul (fun t ht => (kernel t ht).continuousWithinAt)
  have integralB : IntervalIntegrable (fun t : ℝ => ((1+0.000002)*t)/t^3) volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    exact ((continuousAt_const.mul continuousAt_id).div (continuousAt_id.pow 3)
      (pow_ne_zero _ (ha.trans_le (Set.uIcc_of_le hab ▸ ht).1).ne')).continuousWithinAt
  have integralUpper := intervalIntegral.integral_mono_on hab integralA integralB
    (fun t ht => div_le_div_of_nonneg_right
      (theta_relative theta (ha.trans_le ht.1) (hlog.trans (log_le_log ha ht.1))).2
      (pow_nonneg (ha.trans_le ht.1).le 3))
  have primitive (t : ℝ) (ht : t ∈ Set.uIcc a b) :
      HasDerivAt (fun x : ℝ => -(1+0.000002)/x) (((1+0.000002)*t)/t^3) t := by
    have tn := (ha.trans_le (Set.uIcc_of_le hab ▸ ht).1).ne'
    convert (hasDerivAt_inv tn).const_mul (-(1+0.000002)) using 1
    · ext x
      simp only [div_eq_mul_inv]
    · field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt primitive integralB] at integralUpper
  rw [partial_summation ha hab]
  have etaA : ((1-0.000002)*a)/a^2 = (1-0.000002)/a := by field_simp
  have etaB : ((1+0.000002)*b)/b^2 = (1+0.000002)/b := by field_simp
  rw [etaA] at endpointA
  rw [etaB] at endpointB
  have hedge : (0:ℝ) ≤ 0.000002/b := by positivity
  simp only [div_eq_mul_inv] at endpointA endpointB integralUpper hedge ⊢
  linarith only [endpointA,endpointB,integralUpper,hedge]

private theorem closed_endpoint {a : ℝ} (ha : 0 < a) (hlog : 100 ≤ log a) :
    log a/a ≤ 0.00002 := by
  have logThreshold : log (1048576:ℝ) = 20*log 2 := by
    rw [show (1048576:ℝ) = 2^20 by norm_num, log_pow]
    norm_num
  have threshold : 1048576 ≤ a := by
    apply le_of_not_gt
    intro h
    have q := log_le_log ha h.le
    rw [logThreshold] at q
    linarith only [q,hlog,log_two_lt_d9]
  have ratio := log_le_sub_one_of_pos (show 0 < a/1048576 by positivity)
  rw [log_div ha.ne' (by norm_num : (1048576:ℝ) ≠ 0),logThreshold] at ratio
  apply (div_le_iff₀ ha).mpr
  linarith only [ratio,threshold,log_two_lt_d9]

/-- A positive dyadic prime second moment with prime-dependent support. -/
theorem sum_le {P C : ℝ} (hp : 0 < P) (hc : 100 ≤ C) (theta : Theta4) (S : Finset ℕ)
    (support : ∀ p ∈ S, p.Prime ∧ P ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*P ∧ C ≤ log p) :
    (∑ p ∈ S, 1/(p:ℝ)^2) ≤ 0.501/(P*C) := by
  have cp : 0 < C := by linarith only [hc]
  let a := max P (exp C)
  let b := 2*P
  have ap : 0 < a := hp.trans_le (le_max_left ..)
  have ac : C ≤ log a := (le_log_iff_exp_le ap).mpr (le_max_right ..)
  have an : 100 ≤ log a := hc.trans ac
  have actual (p : ℕ) (mem : p ∈ S) : a ≤ (p : ℝ) := by
    obtain ⟨prime, low, _, logarithm⟩ := support p mem
    have pp : 0 < (p : ℝ) := by exact_mod_cast prime.pos
    exact max_le low (by simpa only [exp_log pp] using exp_le_exp.mpr logarithm)
  by_cases hab : a ≤ b
  · let openPart := S.filter (fun p : ℕ => a < (p:ℝ))
    let leftPart := S.filter (fun p : ℕ => ¬ a < (p:ℝ))
    have inside : openPart ⊆ intervalPrimes a b := by
      intro p mem
      obtain ⟨mem,lo⟩ := mem_filter.mp mem
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt ap.le).mpr lo,
        (Nat.le_floor_iff (ap.le.trans hab)).mpr (support p mem).2.2.1⟩,(support p mem).1⟩
    have open_bound : (∑ p ∈ openPart,log (p:ℝ)/(p:ℝ)^2) ≤ (1+0.000006)/a-1/b := by
      refine (sum_le_sum_of_subset_of_nonneg inside (fun p mem _ => ?_)).trans
        (open_interval_upper theta ap hab an)
      exact div_nonneg (log_nonneg (by exact_mod_cast (mem_filter.mp mem).2.one_le)) (sq_nonneg _)
    have at_a (p : ℕ) (mem : p ∈ leftPart) : (p:ℝ) = a :=
      (le_of_not_gt (mem_filter.mp mem).2).antisymm (actual p (mem_filter.mp mem).1)
    have few : leftPart.card ≤ 1 := by
      apply card_le_one.mpr
      intro p mp q mq
      exact Nat.cast_inj.mp ((at_a p mp).trans (at_a q mq).symm)
    have edge : log a/a^2 ≤ 0.00002/a := by
      have e := div_le_div_of_nonneg_right (closed_endpoint ap an) ap.le
      rwa [div_div, ← pow_two] at e
    have left_bound : (∑ p ∈ leftPart,log (p:ℝ)/(p:ℝ)^2) ≤ 0.00002/a := by
      calc
        _ ≤ ∑ _ ∈ leftPart,0.00002/a := sum_le_sum (fun p mem => by rw [at_a p mem]; exact edge)
        _ = (leftPart.card:ℝ)*(0.00002/a) := by simp
        _ ≤ _ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (show (leftPart.card:ℝ) ≤ 1 by exact_mod_cast few) (by positivity : 0 ≤ 0.00002/a)
    have split : (∑ p ∈ openPart,log (p:ℝ)/(p:ℝ)^2)+(∑ p ∈ leftPart,log (p:ℝ)/(p:ℝ)^2) =
        ∑ p ∈ S,log (p:ℝ)/(p:ℝ)^2 := sum_filter_add_sum_filter_not S _ _
    have approxA : (1+0.000026)/a ≤ (1+0.000026)/P :=
      div_le_div_of_nonneg_left (by norm_num) hp (le_max_left P (exp C))
    have approxB : 1/b = 0.5/P := by dsimp [b]; field_simp; norm_num
    have ceiling : (∑ p ∈ S,log (p:ℝ)/(p:ℝ)^2) ≤ 0.501/P := by
      rw [← split]
      have w : 0 ≤ (0.000974:ℝ)/P := by positivity
      simp only [div_eq_mul_inv] at open_bound left_bound approxA approxB w ⊢
      linarith only [open_bound,left_bound,approxA,approxB,w]
    have lower : C*(∑ p ∈ S,1/(p:ℝ)^2) ≤ ∑ p ∈ S,log (p:ℝ)/(p:ℝ)^2 := by
      rw [mul_sum]
      exact sum_le_sum (fun p mem => by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (support p mem).2.2.2 (sq_nonneg _))
    rw [← div_div]
    apply (le_div_iff₀ cp).mpr
    rw [mul_comm]
    exact lower.trans ceiling
  · have empty : S = ∅ := by
      refine not_nonempty_iff_eq_empty.mp ?_
      rintro ⟨p,mem⟩
      exact hab ((actual p mem).trans (support p mem).2.2.1)
    rw [empty,sum_empty]
    positivity

#print axioms sum_le

end
end OppermannP2.PrimeReciprocalSquare
