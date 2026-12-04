module

public import LegendreP2.DyadicPrimeMass

@[expose] public section

namespace LegendreP2.DyadicPrimeMass
open Real MeasureTheory Finset Cutpoints DusartReduction
noncomputable section

private def taper (T t : ℝ) := 1-log t/T
private def density (T t : ℝ) := t⁻¹/T
private def partialMass (t : ℝ) := cumulative ⌊t⌋₊
private def anti (H T t : ℝ) := (H*log t+log t*log (log t)-log t)/T

private theorem taper_d (T : ℝ) {t : ℝ} (ht : 0<t) :
    HasDerivAt (taper T) (-density T t) t := by
  change HasDerivAt (fun u : ℝ => 1-log u/T) (-(t⁻¹/T)) t
  exact ((hasDerivAt_log ht.ne').div_const T).const_sub 1

private theorem anti_d (H T : ℝ) {t : ℝ} (ht : 1<t) :
    HasDerivAt (anti H T) (density T t*(H+log (log t))) t := by
  have tp : 0<t := by linarith
  have lp := log_pos ht
  have dl := hasDerivAt_log tp.ne'
  apply ((((dl.const_mul H).add (dl.mul (dl.log lp.ne'))).sub dl).div_const T).congr_deriv
  unfold density
  field_simp
  ring

/-- Abel summation against the decreasing logarithmic weight. The same
650/L^5 error controls every prefix (a,t], so charging the weight costs
at most its value at the left endpoint times this error. -/
theorem weighted_error (theta : Theta4) {a b L T : ℝ}
    (ha : 2≤a) (hab : a≤b) (hl : 26≤L) (hlog : L≤log a)
    (width : log (b/a)≤0.7) (cap : log b≤T) :
    (∑ p∈(Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime,(1-log p/T)/p) ≤
      log (log b)-log (log a)-(log b-log a)/T+650/L^5 := by
  have pa : 0<a := by linarith
  have pb := pa.trans_le hab
  have la : 0<log a := by linarith
  have lb := la.trans_le (log_le_log pa hab)
  have Tp : 0<T := lb.trans_le cap
  have positive (t : ℝ) (ht : t∈Set.Icc a b) : 0<t := pa.trans_le ht.1
  have inside (t : ℝ) (ht : t∈Set.uIcc a b) : t∈Set.Icc a b := by rwa [Set.uIcc_of_le hab] at ht
  have co : ContinuousOn (density T) (Set.uIcc a b) := by
    intro t ht
    have p := positive t (inside t ht)
    unfold density
    fun_prop (disch := positivity)
  have gd : IntegrableOn (deriv (taper T)) (Set.Icc a b) := by
    apply ContinuousOn.integrableOn_Icc
    apply (co.neg.mono (by rw [Set.uIcc_of_le hab])).congr
    intro t ht
    exact (taper_d T (positive t ht)).deriv
  have abel := sum_mul_eq_sub_sub_integral_mul Cutpoints.term pa.le hab
    (fun t ht => (taper_d T (positive t ht)).differentiableAt) gd
  have cum (t : ℝ) : (∑ p∈Icc 0 ⌊t⌋₊,Cutpoints.term p) = partialMass t := by
    simp [partialMass,cumulative,Nat.range_succ_eq_Icc_zero]
  simp only [cum] at abel
  rw [←intervalIntegral.integral_of_le hab] at abel
  have dInt : (∫ t in a..b,deriv (taper T) t*partialMass t) =
      -(∫ t in a..b,density T t*partialMass t) := by
    rw [←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    change deriv (taper T) t * _ = -(_ * _)
    rw [(taper_d T (positive t (inside t ht))).deriv,neg_mul]
  rw [dInt,sub_neg_eq_add] at abel
  have ls : (∑ p∈(Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime,(1-log p/T)/p) =
      ∑ p∈Ioc ⌊a⌋₊ ⌊b⌋₊,taper T p * Cutpoints.term p := by
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases pr : p.Prime <;> simp [taper,Cutpoints.term,pr,div_eq_mul_inv]
  let H := partialMass a-log (log a)+650/L^5
  have upper (t : ℝ) (ht : t∈Set.Icc a b) : partialMass t≤H+log (log t) := by
    have ratio : log (t/a)≤0.7 := by
      apply le_trans _ width
      exact log_le_log (div_pos (positive t ht) pa) (by gcongr; exact ht.2)
    have err := (abs_le.mp (reciprocal_error theta ha ht.1 hl hlog ratio)).2
    dsimp [partialMass,H,D] at *
    linarith only [err]
  have mono : Monotone partialMass := by
    intro x y h
    apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ (Nat.floor_mono h)))
    intro i _ _
    unfold Cutpoints.term
    split <;> positivity
  have mc : ContinuousOn (fun t => density T t*(H+log (log t))) (Set.uIcc a b) := by
    intro t ht
    have p := positive t (inside t ht)
    have l := la.trans_le (log_le_log pa (inside t ht).1)
    unfold density
    fun_prop (disch := positivity)
  have integral : (∫ t in a..b,density T t*partialMass t) ≤ anti H T b-anti H T a := by
    rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=anti H T) (f':=fun t => density T t*(H+log (log t)))
      (fun t ht => anti_d H T (by linarith [(inside t ht).1])) mc.intervalIntegrable]
    apply intervalIntegral.integral_mono_on hab (mono.intervalIntegrable.continuousOn_mul co) mc.intervalIntegrable
    intro t ht
    apply mul_le_mul_of_nonneg_left (upper t ht)
    have p := positive t ht
    unfold density
    positivity
  have nonneg : 0≤taper T b := by
    unfold taper
    exact sub_nonneg.mpr ((div_le_one Tp).mpr cap)
  have last := mul_le_mul_of_nonneg_left (upper b ⟨hab,le_rfl⟩) nonneg
  rw [ls,abel]
  calc
    _ ≤ taper T b*(H+log (log b))-taper T a*partialMass a+(anti H T b-anti H T a) := by linarith only [last,integral]
    _ = log (log b)-log (log a)-(log b-log a)/T+(650/L^5)*taper T a := by unfold taper anti H; ring
    _ ≤ _ := by
      apply add_le_add le_rfl
      calc
        _ ≤ (650/L^5)*1 := mul_le_mul_of_nonneg_left (sub_le_self _ (div_nonneg la.le Tp.le)) (by
          have lpos : 0<L := by linarith
          positivity)
        _ = _ := mul_one _

/-- The two alternatives used for each marked quarter-bit block. -/
theorem weighted_block (theta : Theta4) {a b Y : ℕ} (hab : a<b) (span : b≤a+4)
    (minLog : 26≤69*a/400) (hy : b≤Y) :
    let x := ((b:ℝ)-a)/a
    let U := x-x^2/2+x^3/3+650/((69*a/400:ℕ):ℝ)^5
    (∑ p∈block a b, (1-log p/log (boundary Y))/p) ≤
      min ((1-(a:ℝ)/Y)*U) (U-((b:ℝ)-a)/Y) := by
  dsimp only
  obtain ⟨ha,ab,base,short,ratio⟩ := block_geometry hab span minLog
  have pa : 0<(a:ℝ) := by exact_mod_cast (show 0<a by omega)
  have py : 0<(Y:ℝ) := by exact_mod_cast (show 0<Y by omega)
  have lp : 0<log (2:ℝ) := log_pos (by norm_num)
  have ty : 0<log (boundary Y) := by rw [boundary_log]; positivity
  have cap : log (boundary b) ≤ log (boundary Y) := by
    rw [boundary_log,boundary_log]
    gcongr
  have leftEq : log (boundary a)/log (boundary Y)=(a:ℝ)/Y := by
    rw [boundary_log,boundary_log]
    field_simp
  have subEq : (log (boundary b)-log (boundary a))/log (boundary Y)=((b:ℝ)-a)/Y := by
    rw [boundary_log,boundary_log,boundary_log]
    field_simp
  have no : 0≤1-(a:ℝ)/Y := sub_nonneg.mpr ((div_le_one py).mpr (by exact_mod_cast hab.le.trans hy))
  apply le_min
  · apply le_trans _ (mul_le_mul_of_nonneg_left (block_bounds theta hab span minLog).2 no)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨pr,low,_⟩ := (mem_block (by omega) hab.le).mp hp
    have logLow := log_le_log (by linarith : 0<boundary a) low
    have weight : 1-log p/log (boundary Y)≤1-(a:ℝ)/Y := by
      rw [←leftEq]
      gcongr
    simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_right weight (by positivity : 0≤(p:ℝ)⁻¹)
  · have h := weighted_error theta ha ab (by exact_mod_cast minLog) base short cap
    rw [ratio,subEq] at h
    have logUp := (log_bounds (div_nonneg (sub_nonneg.mpr (show (a:ℝ)≤b by exact_mod_cast hab.le)) pa.le)).2
    unfold block
    linarith only [h,logUp]

end
end LegendreP2.DyadicPrimeMass
