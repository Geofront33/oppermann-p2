import LegendreP2.DyadicPrimeMass
import Mathlib.NumberTheory.AbelSummation

/-! Explicit Chebyshev bounds for the logarithmically weighted prime
measure used by the smooth reciprocal-energy recurrence. -/

namespace OppermannP2.LogWeightedPrimeInterval

open Finset MeasureTheory Real
open LegendreP2.DyadicPrimeMass (Theta4)
open scoped Classical

noncomputable section

def intervalMass (a b : ℝ) : ℝ :=
  ∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, log (p:ℝ)/p

private theorem interval_mass_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    intervalMass a b = Chebyshev.theta b/b-Chebyshev.theta a/a+
      ∫ t in a..b, Chebyshev.theta t/t^2 := by
  let weight (p : ℕ) : ℝ := if p.Prime then log (p:ℝ) else 0
  have derivative (t : ℝ) (ht : t ∈ Set.Icc a b) :
      deriv (fun x : ℝ => x⁻¹) t = -(t^2)⁻¹ :=
    (hasDerivAt_inv (ha.trans_le ht.1).ne').deriv
  have integrable : IntegrableOn (deriv (fun x : ℝ => x⁻¹)) (Set.Icc a b) := by
    apply ContinuousOn.integrableOn_Icc
    refine ContinuousOn.congr ?_ derivative
    intro t ht
    have hn := (ha.trans_le ht.1).ne'
    exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero _ hn)).neg.continuousWithinAt
  have abel := sum_mul_eq_sub_sub_integral_mul weight (f:=fun x : ℝ => x⁻¹) ha.le hab
    (fun t ht => (hasDerivAt_inv (ha.trans_le ht.1).ne').differentiableAt) integrable
  have prefixSum (x : ℝ) : (∑ p ∈ Icc 0 ⌊x⌋₊,weight p) = Chebyshev.theta x := by
    rw [Chebyshev.theta_eq_sum_Icc,sum_filter]
  have lhs : (∑ p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (p:ℝ)⁻¹*weight p) = intervalMass a b := by
    unfold intervalMass
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases prime : p.Prime <;> simp [weight,prime,div_eq_mul_inv,mul_comm]
  simp_rw [prefixSum] at abel
  rw [lhs,← intervalIntegral.integral_of_le hab] at abel
  have integralEq : (∫ t in a..b, deriv (fun x : ℝ => x⁻¹) t * Chebyshev.theta t) =
      -(∫ t in a..b, Chebyshev.theta t/t^2) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr ?_
    intro t ht
    change deriv (fun x : ℝ => x⁻¹) t * Chebyshev.theta t = -(Chebyshev.theta t/t^2)
    rw [derivative t (Set.uIcc_of_le hab ▸ ht)]
    ring
  rw [integralEq,sub_neg_eq_add] at abel
  simpa only [div_eq_mul_inv,mul_comm] using abel

private theorem error_integral {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (theoremTheta : Theta4) :
    (∫ t in a..b, (Chebyshev.theta t-t)/t^2) ≤ 151.3/(3*log a^3) := by
  let majorant (t : ℝ) := 151.3/(t*log t^4)
  have p (t : ℝ) (ht : t ∈ Set.uIcc a b) : 1 < t :=
    (by norm_num : (1:ℝ) < 2).trans_le (ha.trans (Set.uIcc_of_le hab ▸ ht).1)
  have majorantContinuous : ContinuousOn majorant (Set.uIcc a b) := by
    intro t ht
    have tn : t ≠ 0 := (zero_lt_one.trans (p t ht)).ne'
    have ln : log t ≠ 0 := (log_pos (p t ht)).ne'
    exact (continuousAt_const.div (continuousAt_id.mul ((continuousAt_log tn).pow 4))
      (mul_ne_zero tn (pow_ne_zero _ ln))).continuousWithinAt
  have errorIntegrable : IntervalIntegrable (fun t => (Chebyshev.theta t-t)/t^2) volume a b := by
    have kernelContinuous : ContinuousOn (fun t : ℝ => (t^2)⁻¹) (Set.uIcc a b) := by
      intro t ht
      exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero _ (zero_lt_one.trans (p t ht)).ne')).continuousWithinAt
    have thetaIntegrable : IntervalIntegrable Chebyshev.theta volume a b := Chebyshev.theta_mono.intervalIntegrable
    have idIntegrable : IntervalIntegrable (fun t : ℝ => t) volume a b := continuous_id.intervalIntegrable a b
    simpa only [div_eq_mul_inv,mul_comm] using (thetaIntegrable.sub idIntegrable).continuousOn_mul kernelContinuous
  refine (intervalIntegral.integral_mono_on hab errorIntegrable majorantContinuous.intervalIntegrable ?_).trans ?_
  · intro t ht
    have ht' : t ∈ Set.uIcc a b := Set.uIcc_of_le hab ▸ ht
    have t0 := zero_lt_one.trans (p t ht')
    have L0 := log_pos (p t ht')
    have upper := le_abs_self (Chebyshev.theta t-t) |>.trans (theoremTheta t (ha.trans ht.1))
    calc
      _ ≤ (151.3*t/log t^4)/t^2 := div_le_div_of_nonneg_right upper (sq_nonneg _)
      _ = majorant t := by unfold majorant; field_simp
  have primitive (t : ℝ) (ht : t ∈ Set.uIcc a b) :
      HasDerivAt (fun x : ℝ => -(151.3/(3*log x^3))) (majorant t) t := by
    have t0 := zero_lt_one.trans (p t ht)
    have L0 := log_pos (p t ht)
    have base := ((((Real.hasDerivAt_log t0.ne').pow 3).const_mul 3).inv
      (by positivity : (3:ℝ)*log t^3 ≠ 0)).const_mul (-151.3)
    unfold majorant
    convert base using 1
    · funext x
      change -(151.3/(3*log x^3)) = (-151.3)*(3*log x^3)⁻¹
      rw [div_eq_mul_inv]
      ring
    · simp only [Pi.pow_apply] at *
      field_simp [t0.ne',L0.ne']
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt primitive majorantContinuous.intervalIntegrable]
  have bp : 0 < log b := log_pos (by linarith only [ha,hab])
  have endNonneg : 0 ≤ 151.3/(3*log b^3) := by positivity
  linarith only [endNonneg]

/-- The open-left logarithmic prime sum has a short explicit additive
error, independent of how far apart the endpoints are. -/
theorem interval_mass_le {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (theoremTheta : Theta4) :
    intervalMass a b ≤ log b-log a + 2*151.3/log a^4+151.3/(3*log a^3) := by
  have ap : 0 < a := by linarith only [ha]
  have bp := ap.trans_le hab
  have lap : 0 < log a := log_pos (by linarith only [ha])
  have endpoints : Chebyshev.theta b/b-Chebyshev.theta a/a ≤ 2*151.3/log a^4 := by
    have endpoint (x : ℝ) (hx : 2 ≤ x) : |Chebyshev.theta x/x-1| ≤ 151.3/log x^4 := by
      have xp : 0 < x := by linarith only [hx]
      calc
        _ = |(Chebyshev.theta x-x)/x| := by rw [sub_div,div_self xp.ne']
        _ = |Chebyshev.theta x-x|/x := by rw [abs_div,abs_of_pos xp]
        _ ≤ (151.3*x/log x^4)/x := div_le_div_of_nonneg_right (theoremTheta x hx) xp.le
        _ = _ := by field_simp
    have b' := (abs_le.mp (endpoint b (ha.trans hab))).2
    have a' := (abs_le.mp (endpoint a ha)).1
    have err := div_le_div_of_nonneg_left (show 0 ≤ (151.3:ℝ) by norm_num) (pow_pos lap _)
      (pow_le_pow_left₀ lap.le (log_le_log ap hab) 4)
    calc
      _ = (Chebyshev.theta b/b-1)-(Chebyshev.theta a/a-1) := by ring
      _ ≤ 151.3/log b^4-(-(151.3/log a^4)) := sub_le_sub b' a'
      _ = 151.3/log b^4+151.3/log a^4 := sub_neg_eq_add _ _
      _ ≤ 2*151.3/log a^4 := by simpa only [two_mul,add_div] using add_le_add err le_rfl
  have pos (t : ℝ) (ht : t ∈ Set.uIcc a b) : 0 < t := ap.trans_le (Set.uIcc_of_le hab ▸ ht).1
  have integrand : (∫ t in a..b, Chebyshev.theta t/t^2) =
      log b-log a + ∫ t in a..b, (Chebyshev.theta t-t)/t^2 := by
    have kernel : ContinuousOn (fun t : ℝ => (t^2)⁻¹) (Set.uIcc a b) := fun t ht =>
      ((continuousAt_id.pow 2).inv₀ (pow_ne_zero _ (pos t ht).ne')).continuousWithinAt
    have errors : IntervalIntegrable (fun t => (Chebyshev.theta t-t)/t^2) volume a b := by
      have thetaIntegrable : IntervalIntegrable Chebyshev.theta volume a b := Chebyshev.theta_mono.intervalIntegrable
      have idIntegrable : IntervalIntegrable (fun t : ℝ => t) volume a b := continuous_id.intervalIntegrable a b
      simpa only [div_eq_mul_inv,mul_comm] using (thetaIntegrable.sub idIntegrable).continuousOn_mul kernel
    have inverse : ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc a b) := fun t ht =>
      (continuousAt_id.inv₀ (pos t ht).ne').continuousWithinAt
    have log_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => Real.hasDerivAt_log (pos t ht).ne') inverse.intervalIntegrable
    rw [← log_eq,← intervalIntegral.integral_add inverse.intervalIntegrable errors]
    apply intervalIntegral.integral_congr
    intro t ht
    change Chebyshev.theta t/t^2 = t⁻¹+(Chebyshev.theta t-t)/t^2
    field_simp [(pos t ht).ne']; ring
  rw [interval_mass_eq ap hab,integrand]
  linarith only [endpoints,error_integral ha hab theoremTheta]

/-- A closed interval above the finite prime table can be charged with a
single absolute constant, including a prime at the left endpoint. -/
theorem mass_le_from_1024 {a b : ℝ} {P : Finset ℕ} (ha : 1024 ≤ a) (hab : a ≤ b)
    (theoremTheta : Theta4) (support : ∀ p ∈ P, p.Prime ∧ a ≤ (p:ℝ) ∧ (p:ℝ) ≤ b) :
    (∑ p ∈ P,log (p:ℝ)/p) ≤ log b-log a+0.30 := by
  let openPart := P.filter (fun p : ℕ => a < (p:ℝ))
  let leftPart := P.filter (fun p : ℕ => ¬ a < (p:ℝ))
  have ap : 0 < a := by linarith only [ha]
  have log1024 : log 1024 = 10*log 2 := by
    rw [show (1024:ℝ) = 2^10 by norm_num,log_pow]
    norm_num
  have logLower : 6.93 ≤ log a := by
    have p := (log_le_log (by norm_num : 0 < (1024:ℝ)) ha)
    rw [log1024] at p
    linarith only [p,log_two_gt_d9]
  have logUpper : log a ≤ 8*a/1024 := by
    have p := log_le_sub_one_of_pos (show 0 < a/1024 by positivity)
    rw [log_div ap.ne' (by norm_num : (1024:ℝ) ≠ 0),log1024] at p
    linarith only [p,log_two_lt_d9,ha]
  have edge : log a/a ≤ 0.008 := (div_le_iff₀ ap).mpr (by linarith only [logUpper,ha])
  have side (q : ℕ) (hq : q ∈ leftPart) : (q:ℝ) = a := by
    obtain ⟨mem,low⟩ := mem_filter.mp hq
    exact (le_of_not_gt low).antisymm (support q mem).2.1
  have few : leftPart.card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    exact Nat.cast_inj.mp ((side p hp).trans (side q hq).symm)
  have leftBound : (∑ p ∈ leftPart,log (p:ℝ)/p) ≤ 0.008 := by
    have cardBound : (leftPart.card:ℝ) ≤ 1 := by exact_mod_cast few
    calc
      _ ≤ ∑ _ ∈ leftPart,(0.008:ℝ) := sum_le_sum (fun p hp => by rw [side p hp]; exact edge)
      _ = (leftPart.card:ℝ)*0.008 := by simp
      _ ≤ _ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right cardBound (by norm_num : (0:ℝ) ≤ 0.008)
  have inside : openPart ⊆ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    intro q hq
    obtain ⟨mem,lt⟩ := mem_filter.mp hq
    obtain ⟨prime,_,up⟩ := support q mem
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt ap.le).mpr lt,
      (Nat.le_floor_iff (ap.le.trans hab)).mpr up⟩,prime⟩
  have sumBound : (∑ p ∈ openPart,log (p:ℝ)/p) ≤ intervalMass a b := by
    apply sum_le_sum_of_subset_of_nonneg inside
    intro p hp _
    exact div_nonneg (log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le)) (Nat.cast_nonneg _)
  have tail := interval_mass_le (by linarith only [ha]) hab theoremTheta
  have e₁ : (2*151.3:ℝ)/log a^4 ≤ 2*151.3/(6.93:ℝ)^4 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) logLower _)
  have e₂ : (151.3:ℝ)/(3*log a^3) ≤ 151.3/(3*(6.93:ℝ)^3) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) logLower _) (by norm_num))
  have split : (∑ p ∈ openPart,log (p:ℝ)/p)+(∑ p ∈ leftPart,log (p:ℝ)/p) =
      ∑ p ∈ P,log (p:ℝ)/p := sum_filter_add_sum_filter_not P _ _
  rw [← split]
  have total := add_le_add (sumBound.trans tail) leftBound
  have numeric : (2*151.3:ℝ)/(6.93:ℝ)^4+151.3/(3*(6.93:ℝ)^3)+0.008 ≤ 0.30 := by norm_num
  linarith only [e₁,e₂,total,numeric]

#print axioms interval_mass_le
#print axioms mass_le_from_1024

end
end OppermannP2.LogWeightedPrimeInterval
