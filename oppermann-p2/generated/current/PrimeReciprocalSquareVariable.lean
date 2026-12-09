import PrimeReciprocalSquare77

/-! The dyadic prime reciprocal-square bound retains the explicit
prime-counting error at the actual logarithmic threshold. -/

namespace OppermannP2.PrimeReciprocalSquareVariable

open Finset MeasureTheory Real
open LegendreP2.DyadicPrimeMass (Theta4)
open private intervalPrimes partial_summation from PrimeReciprocalSquare
open scoped Classical

noncomputable section

def thetaError (C : ℝ) : ℝ := 151.3/C^4

def factor (C : ℝ) : ℝ := 0.5+3*thetaError C+C*exp (-C)

theorem factor_nonneg {C : ℝ} (h : 0 ≤ C) : 0 ≤ factor C := by
  unfold factor thetaError
  positivity

private theorem log_endpoint_antitone {a b : ℝ} (a1 : 1 ≤ a) (ab : a ≤ b) :
    b*exp (-b) ≤ a*exp (-a) := by
  have d0 : 0 ≤ b-a := sub_nonneg.mpr ab
  have bound : b ≤ a*exp (b-a) := by
    have first : b ≤ a*(1+(b-a)) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr a1) d0]
    exact first.trans (mul_le_mul_of_nonneg_left
      (by simpa only [add_comm] using add_one_le_exp (b-a)) (by linarith only [a1]))
  calc
    _ ≤ (a*exp (b-a))*exp (-b) := mul_le_mul_of_nonneg_right bound (exp_pos _).le
    _ = _ := by rw [mul_assoc,←exp_add,show b-a+ -b = -a by ring]

theorem factor_antitone {a b : ℝ} (a1 : 1 ≤ a) (ab : a ≤ b) : factor b ≤ factor a := by
  have a0 : 0 < a := by linarith only [a1]
  have theta : thetaError b ≤ thetaError a :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ a0.le ab 4)
  unfold factor
  linarith only [theta,log_endpoint_antitone a1 ab]

theorem scaled_antitone {a b : ℝ} (a1 : 1 ≤ a) (ab : a ≤ b) :
    factor b/b ≤ factor a/a := by
  have a0 : 0 < a := by linarith only [a1]
  exact (div_le_div_of_nonneg_right (factor_antitone a1 ab) (a0.trans_le ab).le).trans
    (div_le_div_of_nonneg_left (factor_nonneg a0.le) a0 ab)

private theorem theta_relative (theta : Theta4) {C t : ℝ}
    (h4 : 4 ≤ C) (hp : 0 < t) (hlog : C ≤ log t) :
    (1-thetaError C)*t ≤ Chebyshev.theta t ∧ Chebyshev.theta t ≤ (1+thetaError C)*t := by
  have ht : 2 ≤ t := by
    apply le_of_not_gt
    intro small
    have q := log_le_log hp small.le
    linarith only [q,h4,hlog,log_two_lt_d9]
  have cp : 0 < C := by linarith only [h4]
  have h : (151.3:ℝ)/log t^4 ≤ thetaError C :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ cp.le hlog 4)
  have bound : |Chebyshev.theta t-t| ≤ thetaError C*t := (theta t ht).trans (by
    rw [mul_comm (151.3:ℝ),mul_div_assoc,mul_comm (thetaError C)]
    exact mul_le_mul_of_nonneg_left h hp.le)
  obtain ⟨low,high⟩ := abs_le.mp bound
  constructor <;> linarith only [low,high]

private theorem open_interval_upper (theta : Theta4) {a b C : ℝ} (h4 : 4 ≤ C) (ha : 0 < a) (hab : a ≤ b)
    (hlog : C ≤ log a) :
    (∑ p ∈ intervalPrimes a b, log (p : ℝ)/(p : ℝ)^2) ≤
      (1+3*thetaError C)/a-1/b := by
  have hb := ha.trans_le hab
  have endpointA := div_le_div_of_nonneg_right (theta_relative theta h4 ha hlog).1 (sq_nonneg a)
  have endpointB := div_le_div_of_nonneg_right
    (theta_relative theta h4 hb (hlog.trans (log_le_log ha hab))).2 (sq_nonneg b)
  have kernel (t : ℝ) (ht : t ∈ Set.uIcc a b) : ContinuousAt (fun x : ℝ => (x^3)⁻¹) t :=
    (continuousAt_id.pow 3).inv₀ (pow_ne_zero _ (ha.trans_le (Set.uIcc_of_le hab ▸ ht).1).ne')
  have integralA : IntervalIntegrable (fun t : ℝ => Chebyshev.theta t/t^3) volume a b := by
    have base : IntervalIntegrable Chebyshev.theta volume a b := Chebyshev.theta_mono.intervalIntegrable
    simpa only [div_eq_mul_inv,mul_comm] using
      base.continuousOn_mul (fun t ht => (kernel t ht).continuousWithinAt)
  have integralB : IntervalIntegrable (fun t : ℝ => ((1+thetaError C)*t)/t^3) volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    exact ((continuousAt_const.mul continuousAt_id).div (continuousAt_id.pow 3)
      (pow_ne_zero _ (ha.trans_le (Set.uIcc_of_le hab ▸ ht).1).ne')).continuousWithinAt
  have integralUpper := intervalIntegral.integral_mono_on hab integralA integralB
    (fun t ht => div_le_div_of_nonneg_right
      (theta_relative theta h4 (ha.trans_le ht.1) (hlog.trans (log_le_log ha ht.1))).2
      (pow_nonneg (ha.trans_le ht.1).le 3))
  have primitive (t : ℝ) (ht : t ∈ Set.uIcc a b) :
      HasDerivAt (fun x : ℝ => -(1+thetaError C)/x) (((1+thetaError C)*t)/t^3) t := by
    have tn := (ha.trans_le (Set.uIcc_of_le hab ▸ ht).1).ne'
    convert (hasDerivAt_inv tn).const_mul (-(1+thetaError C)) using 1
    · ext x
      simp only [div_eq_mul_inv]
    · field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt primitive integralB] at integralUpper
  rw [partial_summation ha hab]
  have etaA : ((1-thetaError C)*a)/a^2 = (1-thetaError C)/a := by field_simp
  have etaB : ((1+thetaError C)*b)/b^2 = (1+thetaError C)/b := by field_simp
  rw [etaA] at endpointA
  rw [etaB] at endpointB
  have hedge : (0:ℝ) ≤ thetaError C/b := by unfold thetaError; positivity
  simp only [div_eq_mul_inv] at endpointA endpointB integralUpper hedge ⊢
  linarith only [endpointA,endpointB,integralUpper,hedge]

/-- A positive dyadic prime second moment with prime-dependent support. -/
theorem sum_le {P C : ℝ} (hp : 0 < P) (hc : 4 ≤ C) (theta : Theta4) (S : Finset ℕ)
    (support : ∀ p ∈ S, p.Prime ∧ P ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*P ∧ C ≤ log p) :
    (∑ p ∈ S, 1/(p:ℝ)^2) ≤ factor C/(P*C) := by
  have cp : 0 < C := by linarith only [hc]
  let a := max P (exp C)
  let b := 2*P
  have ap : 0 < a := hp.trans_le (le_max_left ..)
  have ac : C ≤ log a := (le_log_iff_exp_le ap).mpr (le_max_right ..)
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
    have open_bound : (∑ p ∈ openPart,log (p:ℝ)/(p:ℝ)^2) ≤ (1+3*thetaError C)/a-1/b := by
      refine (sum_le_sum_of_subset_of_nonneg inside (fun p mem _ => ?_)).trans
        (open_interval_upper theta hc ap hab ac)
      exact div_nonneg (log_nonneg (by exact_mod_cast (mem_filter.mp mem).2.one_le)) (sq_nonneg _)
    have at_a (p : ℕ) (mem : p ∈ leftPart) : (p:ℝ) = a :=
      (le_of_not_gt (mem_filter.mp mem).2).antisymm (actual p (mem_filter.mp mem).1)
    have few : leftPart.card ≤ 1 := by
      apply card_le_one.mpr
      intro p mp q mq
      exact Nat.cast_inj.mp ((at_a p mp).trans (at_a q mq).symm)
    have edge : log a/a^2 ≤ (C*exp (-C))/a := by
      have prod := log_endpoint_antitone (show 1 ≤ C by linarith only [hc]) ac
      rw [exp_neg,exp_log ap,←div_eq_mul_inv] at prod
      exact (by
        simpa only [div_div,←pow_two] using div_le_div_of_nonneg_right prod ap.le)
    have left_bound : (∑ p ∈ leftPart,log (p:ℝ)/(p:ℝ)^2) ≤ (C*exp (-C))/a := by
      calc
        _ ≤ ∑ _ ∈ leftPart,(C*exp (-C))/a := sum_le_sum (fun p mem => by rw [at_a p mem]; exact edge)
        _ = (leftPart.card:ℝ)*((C*exp (-C))/a) := by simp
        _ ≤ _ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (show (leftPart.card:ℝ) ≤ 1 by exact_mod_cast few) (by positivity : 0 ≤ (C*exp (-C))/a)
    have split : (∑ p ∈ openPart,log (p:ℝ)/(p:ℝ)^2)+(∑ p ∈ leftPart,log (p:ℝ)/(p:ℝ)^2) =
        ∑ p ∈ S,log (p:ℝ)/(p:ℝ)^2 := sum_filter_add_sum_filter_not S _ _
    have approxA : (1+3*thetaError C+C*exp (-C))/a ≤ (1+3*thetaError C+C*exp (-C))/P :=
      div_le_div_of_nonneg_left (by unfold thetaError; positivity) hp (le_max_left P (exp C))
    have approxB : 1/b = 0.5/P := by dsimp [b]; field_simp; norm_num
    have ceiling : (∑ p ∈ S,log (p:ℝ)/(p:ℝ)^2) ≤ factor C/P := by
      rw [← split]
      unfold factor
      simp only [div_eq_mul_inv] at open_bound left_bound approxA approxB ⊢
      linarith only [open_bound,left_bound,approxA,approxB]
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
    positivity [factor_nonneg cp.le]


#print axioms sum_le

end
end OppermannP2.PrimeReciprocalSquareVariable
