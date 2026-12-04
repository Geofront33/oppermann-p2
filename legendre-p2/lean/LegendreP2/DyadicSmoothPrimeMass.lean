module

public import LegendreP2.DyadicPrimeMass

@[expose] public section

namespace LegendreP2.DyadicSmooth
open Finset Real MeasureTheory DusartReduction
noncomputable section

def primeMass (x : ℝ) : ℝ := ∑ p∈Nat.primesLE ⌊x⌋₊,log p / p

private theorem mass_sum (x : ℝ) :
    primeMass x = ∑ p∈Icc 0 ⌊x⌋₊,(p:ℝ)⁻¹*moment p := by
  simp only [primeMass,Nat.primesLE,Nat.primesBelow,Nat.range_succ_eq_Icc_zero,sum_filter,moment]
  apply sum_congr rfl
  intro p _
  by_cases hp : p.Prime <;> simp [hp,div_eq_inv_mul]

private theorem partial_moment (t : ℝ) : (∑ p∈Icc 0 ⌊t⌋₊,moment p)=Chebyshev.theta t := by
  rw [Chebyshev.theta_eq_sum_Icc,sum_filter]
  rfl

private def sqInv (x : ℝ) := 1/x^2

private theorem invert {t : ℝ} (p : 0<t) : HasDerivAt (fun x:ℝ => x⁻¹) (-sqInv t) t := by
  apply (hasDerivAt_inv p.ne').congr_deriv
  simp [sqInv,one_div]

private theorem tail_identity {a b : ℝ} (ha : 1<a) (hab : a≤b) :
    primeMass b-primeMass a-(log b-log a) =
      b⁻¹*E b-a⁻¹*E a+∫ t in a..b,sqInv t*E t := by
  have pa : 0<a := by linarith
  have pb := pa.trans_le hab
  have pos (t : ℝ) (ht : t∈Set.uIcc a b) : 0<t := by
    rw [Set.uIcc_of_le hab] at ht
    exact pa.trans_le ht.1
  have cont : ContinuousOn sqInv (Set.uIcc a b) := by
    intro t ht
    have pt := pos t ht
    unfold sqInv
    fun_prop (disch := positivity)
  have dif (t : ℝ) (ht : t∈Set.Icc a b) := (invert (pa.trans_le ht.1)).differentiableAt
  have integr : IntegrableOn (deriv (fun x:ℝ => x⁻¹)) (Set.Icc a b) := by
    apply ContinuousOn.integrableOn_Icc
    refine (cont.neg.mono (by rw [Set.uIcc_of_le hab])).congr ?_
    exact fun t ht => (invert (pa.trans_le ht.1)).deriv
  have abel := sum_mul_eq_sub_sub_integral_mul moment pa.le hab dif integr
  simp only [partial_moment] at abel
  rw [←intervalIntegral.integral_of_le hab] at abel
  have di : (∫ t in a..b,deriv (fun x:ℝ => x⁻¹) t*Chebyshev.theta t) =
      -(∫ t in a..b,sqInv t*Chebyshev.theta t) := by
    rw [←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    change deriv (fun x:ℝ => x⁻¹) t * _ = -(_ * _)
    rw [(invert (pos t ht)).deriv]
    ring
  rw [di,sub_neg_eq_add] at abel
  have masses : primeMass b-primeMass a = ∑ p∈Ioc ⌊a⌋₊ ⌊b⌋₊,(p:ℝ)⁻¹*moment p := by
    rw [mass_sum,mass_sum,←sum_sdiff_eq_sub (Icc_subset_Icc_right (a:=0) (Nat.floor_mono hab))]
    congr 1
    ext p
    simp only [mem_sdiff,mem_Icc,mem_Ioc,Nat.zero_le,true_and,not_le]
    tauto
  have it : IntervalIntegrable (fun t => sqInv t*Chebyshev.theta t) volume a b :=
    Chebyshev.theta_mono.intervalIntegrable.continuousOn_mul cont
  have ii : IntervalIntegrable (fun t => sqInv t*t) volume a b :=
    (cont.mul continuous_id.continuousOn).intervalIntegrable
  have diff : (∫ t in a..b,sqInv t*E t) =
      (∫ t in a..b,sqInv t*Chebyshev.theta t)-(∫ t in a..b,sqInv t*t) := by
    simp only [E,mul_sub]
    exact intervalIntegral.integral_sub it ii
  have main : (∫ t in a..b,sqInv t*t)=log b-log a := by
    calc _ = ∫ t in a..b,t⁻¹ := by
           apply intervalIntegral.integral_congr
           intro t ht
           unfold sqInv
           field_simp [(pos t ht).ne']
         _ = _ := by rw [integral_inv (Set.notMem_uIcc_of_lt pa pb),log_div pb.ne' pa.ne']
  rw [masses,abel,diff,main]
  unfold E
  field_simp <;> ring

private theorem decay {t : ℝ} (h : 1<t) :
    HasDerivAt (fun u:ℝ => -(151.3/(3*log u^3))) (151.3/(t*log t^4)) t := by
  have p : 0<t := by linarith
  have l := log_pos h
  have d := (((hasDerivAt_log p.ne').pow 3).const_mul 3).inv (by positivity : (3:ℝ)*log t^3≠0)
  simp only [div_eq_mul_inv]
  apply (d.const_mul 151.3).neg.congr_deriv
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- Closed right endpoints make differences of prefix masses additive at every mesh cut. -/
theorem tail_mass_error (theta : DyadicPrimeMass.Theta4) {a b L : ℝ}
    (ha : 2≤a) (hab : a≤b) (hL : 0<L) (base : L≤log a) :
    |primeMass b-primeMass a-(log b-log a)| ≤ 151.3*(2/L^4+1/(3*L^3)) := by
  have pa : 0<a := by linarith
  have endpt (t : ℝ) (ht : a≤t) : |t⁻¹*E t| ≤ 151.3/L^4 := by
    have pt := pa.trans_le ht
    have lt := base.trans (log_le_log pa ht)
    rw [abs_mul,abs_of_pos (inv_pos.mpr pt)]
    calc _ ≤ t⁻¹*(151.3*t/log t^4) := mul_le_mul_of_nonneg_left (theta t (ha.trans ht)) (by positivity)
         _ = 151.3/log t^4 := by field_simp
         _ ≤ _ := by gcongr
  have pos (t : ℝ) (ht : t∈Set.uIcc a b) : 1<t := by
    rw [Set.uIcc_of_le hab] at ht
    linarith [ht.1]
  have co : ContinuousOn sqInv (Set.uIcc a b) := by
    intro t ht
    have pt : 0<t := by linarith [pos t ht]
    unfold sqInv
    fun_prop (disch := positivity)
  have cm : ContinuousOn (fun t:ℝ => 151.3/(t*log t^4)) (Set.uIcc a b) := by
    intro t ht
    have pt : 0<t := by linarith [pos t ht]
    have lt := log_pos (pos t ht)
    fun_prop (disch := positivity)
  have ie : IntervalIntegrable (fun t => sqInv t*E t) volume a b :=
    (Chebyshev.theta_mono.intervalIntegrable.sub (continuous_id.intervalIntegrable a b)).continuousOn_mul co
  have intbound : |∫ t in a..b,sqInv t*E t| ≤ 151.3/(3*L^3) := calc
    _ ≤ ∫ t in a..b,|sqInv t*E t| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ t in a..b,151.3/(t*log t^4) := by
      apply intervalIntegral.integral_mono_on hab ie.abs cm.intervalIntegrable
      intro t ht
      have pt := pa.trans_le ht.1
      have nn : 0≤sqInv t := by unfold sqInv; positivity
      rw [abs_mul,abs_of_nonneg nn]
      apply (mul_le_mul_of_nonneg_left (theta t (ha.trans ht.1)) nn).trans_eq
      unfold sqInv
      field_simp
    _ = -(151.3/(3*log b^3))+(151.3/(3*log a^3)) := by
      simpa only [sub_neg_eq_add] using intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f:=fun u:ℝ => -(151.3/(3*log u^3))) (fun t ht => decay (pos t ht)) cm.intervalIntegrable
    _ ≤ _ := by
      have lb : 0<log b := hL.trans_le (base.trans (log_le_log pa hab))
      have nn : 0≤151.3/(3*log b^3) := by positivity
      have hs : 151.3/(3*log a^3)≤151.3/(3*L^3) := by gcongr
      linarith
  rw [tail_identity (by linarith) hab]
  calc _ ≤ |b⁻¹*E b-a⁻¹*E a|+|∫ t in a..b,sqInv t*E t| := abs_add_le ..
       _ ≤ (151.3/L^4+151.3/L^4)+151.3/(3*L^3) :=
         add_le_add ((abs_sub _ _).trans (add_le_add (endpt b hab) (endpt a le_rfl))) intbound
       _ = _ := by ring

/-- The tail budget used by each of the twenty-four mesh cells, uniformly
in the dilation of the logarithmic coordinates. -/
theorem scaled_tail (theta : DyadicPrimeMass.Theta4) {τ W t : ℝ}
    (dt : 1≤τ) (start : 5≤t) (last : t≤W) :
    (primeMass (exp (τ*W))-primeMass (exp (τ*t)))/τ ≤
      W-t+151.3*(2/t^4+1/(3*t^3)) := by
  have pt : 0<t := by linarith
  have pd : 0<τ := by linarith
  have base : t≤τ*t := le_mul_of_one_le_left pt.le dt
  have two : 2≤exp (τ*t) := by linarith [Real.add_one_le_exp (τ*t)]
  have m := tail_mass_error theta two (exp_le_exp.mpr (mul_le_mul_of_nonneg_left last pd.le))
    pt (by simpa only [log_exp] using base)
  rw [log_exp,log_exp] at m
  apply (div_le_iff₀ pd).mpr
  have cost : 0≤151.3*(2/t^4+1/(3*t^3)) := by positivity
  have b := le_mul_of_one_le_right cost dt
  linarith only [(abs_le.mp m).2,b]

end
end LegendreP2.DyadicSmooth
