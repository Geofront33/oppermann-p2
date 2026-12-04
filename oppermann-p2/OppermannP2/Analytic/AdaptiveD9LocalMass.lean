import OppermannP2.Analytic.PrimeMass
import OppermannP2.Analytic.ExplicitPrimeEstimates

/-! The finite, signed Chebyshev bound gives a smaller harmonic price to
the initial marked columns, where every prime is below 2^63. -/

namespace OppermannP2.AdaptiveD9LocalMass

open Finset Real MeasureTheory LegendreP2
open LegendreP2.DusartReduction
open LegendreP2.DyadicPrimeMass (log_bounds)
open FinePrimeMass (boundary boundary_log block mem_block block_geometry)
open ExplicitPrimeEstimates (ThetaRoot)
open private ExplicitPrimeEstimates.root_difference_upper from OppermannP2.Analytic.ExplicitPrimeEstimates
open private LegendreP2.DyadicPrimeMass.density LegendreP2.DyadicPrimeMass.taper
  LegendreP2.DyadicPrimeMass.partialMass LegendreP2.DyadicPrimeMass.anti
  LegendreP2.DyadicPrimeMass.taper_d LegendreP2.DyadicPrimeMass.anti_d
  from LegendreP2.DyadicWeightedMass
open private FinePrimeMass.round_div from OppermannP2.Analytic.PrimeMass

noncomputable section

set_option Elab.async false
set_option maxRecDepth 8192

private theorem weighted_prefix_error {a b R T : ℝ}
    (ha : 2≤a) (hab : a≤b) (rp : 0 ≤ R) (cap : log b≤T)
    (pref : ∀ t ∈ Set.Icc a b, D t-D a ≤ R) :
    (∑ p∈(Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime,(1-log p/T)/p) ≤
      log (log b)-log (log a)-(log b-log a)/T+R := by
  have pa : 0<a := by linarith
  have pb := pa.trans_le hab
  have la : 0<log a := log_pos (by linarith)
  have lb := la.trans_le (log_le_log pa hab)
  have Tp : 0<T := lb.trans_le cap
  have positive (t : ℝ) (ht : t∈Set.Icc a b) : 0<t := pa.trans_le ht.1
  have inside (t : ℝ) (ht : t∈Set.uIcc a b) : t∈Set.Icc a b := by rwa [Set.uIcc_of_le hab] at ht
  have co : ContinuousOn (LegendreP2.DyadicPrimeMass.density T) (Set.uIcc a b) := by
    intro t ht
    have p := positive t (inside t ht)
    unfold LegendreP2.DyadicPrimeMass.density
    fun_prop (disch := positivity)
  have gd : IntegrableOn (deriv (LegendreP2.DyadicPrimeMass.taper T)) (Set.Icc a b) := by
    apply ContinuousOn.integrableOn_Icc
    apply (co.neg.mono (by rw [Set.uIcc_of_le hab])).congr
    intro t ht
    exact (LegendreP2.DyadicPrimeMass.taper_d T (positive t ht)).deriv
  have abel := sum_mul_eq_sub_sub_integral_mul Cutpoints.term pa.le hab
    (fun t ht => (LegendreP2.DyadicPrimeMass.taper_d T (positive t ht)).differentiableAt) gd
  have cum (t : ℝ) : (∑ p∈Icc 0 ⌊t⌋₊,Cutpoints.term p) = LegendreP2.DyadicPrimeMass.partialMass t := by
    simp [LegendreP2.DyadicPrimeMass.partialMass,Cutpoints.cumulative,Nat.range_succ_eq_Icc_zero]
  simp only [cum] at abel
  rw [←intervalIntegral.integral_of_le hab] at abel
  have dInt : (∫ t in a..b,deriv (LegendreP2.DyadicPrimeMass.taper T) t*LegendreP2.DyadicPrimeMass.partialMass t) =
      -(∫ t in a..b,LegendreP2.DyadicPrimeMass.density T t*LegendreP2.DyadicPrimeMass.partialMass t) := by
    rw [←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    change deriv (LegendreP2.DyadicPrimeMass.taper T) t * _ = -(_ * _)
    rw [(LegendreP2.DyadicPrimeMass.taper_d T (positive t (inside t ht))).deriv,neg_mul]
  rw [dInt,sub_neg_eq_add] at abel
  have ls : (∑ p∈(Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime,(1-log p/T)/p) =
      ∑ p∈Ioc ⌊a⌋₊ ⌊b⌋₊,LegendreP2.DyadicPrimeMass.taper T p * Cutpoints.term p := by
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases pr : p.Prime <;> simp [LegendreP2.DyadicPrimeMass.taper,Cutpoints.term,pr,div_eq_mul_inv]
  let H := LegendreP2.DyadicPrimeMass.partialMass a-log (log a)+R
  have upper (t : ℝ) (ht : t∈Set.Icc a b) : LegendreP2.DyadicPrimeMass.partialMass t≤H+log (log t) := by
    have err := pref t ht
    dsimp [LegendreP2.DyadicPrimeMass.partialMass,H,D] at *
    linarith only [err]
  have mono : Monotone LegendreP2.DyadicPrimeMass.partialMass := by
    intro x y h
    apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ (Nat.floor_mono h)))
    intro i _ _
    unfold Cutpoints.term
    split <;> positivity
  have mc : ContinuousOn (fun t => LegendreP2.DyadicPrimeMass.density T t*(H+log (log t))) (Set.uIcc a b) := by
    intro t ht
    have p := positive t (inside t ht)
    have l := la.trans_le (log_le_log pa (inside t ht).1)
    unfold LegendreP2.DyadicPrimeMass.density
    fun_prop (disch := positivity)
  have integral : (∫ t in a..b,LegendreP2.DyadicPrimeMass.density T t*LegendreP2.DyadicPrimeMass.partialMass t) ≤ LegendreP2.DyadicPrimeMass.anti H T b-LegendreP2.DyadicPrimeMass.anti H T a := by
    rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=LegendreP2.DyadicPrimeMass.anti H T) (f':=fun t => LegendreP2.DyadicPrimeMass.density T t*(H+log (log t)))
      (fun t ht => LegendreP2.DyadicPrimeMass.anti_d H T (by linarith [(inside t ht).1])) mc.intervalIntegrable]
    apply intervalIntegral.integral_mono_on hab (mono.intervalIntegrable.continuousOn_mul co) mc.intervalIntegrable
    intro t ht
    apply mul_le_mul_of_nonneg_left (upper t ht)
    have p := positive t ht
    unfold LegendreP2.DyadicPrimeMass.density
    positivity
  have nonneg : 0≤LegendreP2.DyadicPrimeMass.taper T b := by
    unfold LegendreP2.DyadicPrimeMass.taper
    exact sub_nonneg.mpr ((div_le_one Tp).mpr cap)
  have last := mul_le_mul_of_nonneg_left (upper b ⟨hab,le_rfl⟩) nonneg
  rw [ls,abel]
  calc
    _ ≤ LegendreP2.DyadicPrimeMass.taper T b*(H+log (log b))-LegendreP2.DyadicPrimeMass.taper T a*LegendreP2.DyadicPrimeMass.partialMass a+(LegendreP2.DyadicPrimeMass.anti H T b-LegendreP2.DyadicPrimeMass.anti H T a) := by linarith only [last,integral]
    _ = log (log b)-log (log a)-(log b-log a)/T+(R)*LegendreP2.DyadicPrimeMass.taper T a := by unfold LegendreP2.DyadicPrimeMass.taper LegendreP2.DyadicPrimeMass.anti H; ring
    _ ≤ _ := by
      apply add_le_add le_rfl
      calc
        _ ≤ (R)*1 := mul_le_mul_of_nonneg_left (sub_le_self _ (div_nonneg la.le Tp.le)) rp
        _ = _ := mul_one _

private theorem root_prefix (root : ThetaRoot) {a b L : ℝ}
    (ha : (2:ℝ)^47 ≤ a) (hab : a ≤ b) (hb : b ≤ (2:ℝ)^63)
    (hl : 0 < L) (hlog : L ≤ log a) :
    D b - D a ≤ 2/(L*(2:ℝ)^23) := by
  have base : (1427:ℝ) ≤ a := (by norm_num : (1427:ℝ) ≤ 2^47).trans ha
  have upper : b ≤ (10:ℝ)^19 := hb.trans (by norm_num)
  have sqrtLower : (2:ℝ)^23 ≤ sqrt a := by
    have nonnegative : 0 ≤ a := (by positivity : (0:ℝ) ≤ 2^47).trans ha
    apply (Real.le_sqrt (by positivity : (0:ℝ) ≤ 2^23) nonnegative).mpr
    exact (by norm_num : (((2:ℝ)^23)^2) ≤ 2^47).trans ha
  exact ExplicitPrimeEstimates.root_difference_upper root base hab upper hl hlog
    (by positivity) sqrtLower

private theorem interval_root_bounds {a b : ℕ} (alo : 752 ≤ a) (bhi : b ≤ 1008) :
    (2:ℝ)^47 ≤ boundary a ∧ boundary b ≤ (2:ℝ)^63 := by
  refine ⟨?_,?_⟩
  · rw [boundary, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have h : (752:ℝ) ≤ a := by exact_mod_cast alo
      linarith)
  · rw [boundary, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have h : (b:ℝ) ≤ 1008 := by exact_mod_cast bhi
      linarith)

theorem weighted_block (root : ThetaRoot) {a b Y : ℕ}
    (alo : 752 ≤ a) (bhi : b ≤ 1008) (hab : a < b) (span : b ≤ a+16)
    (minLog : 26 ≤ 69*a/1600) (hy : b ≤ Y) :
    let x := ((b:ℝ)-a)/a
    let U := x-x^2/2+x^3/3+2/(((69*a/1600:ℕ):ℝ)*(2:ℝ)^23)
    (∑ p∈block a b, (1-log p/log (boundary Y))/p) ≤ min ((1-(a:ℝ)/Y)*U) (U-((b:ℝ)-a)/Y) := by
  dsimp only
  obtain ⟨ha,ab,base,short,ratio⟩ := block_geometry hab span minLog
  have pa : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  have py : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have lp : 0 < log (2:ℝ) := log_pos (by norm_num)
  have ty : 0 < log (boundary Y) := by rw [boundary_log]; positivity
  have cap : log (boundary b) ≤ log (boundary Y) := by
    rw [boundary_log,boundary_log]
    gcongr
  have leftEq : log (boundary a)/log (boundary Y)=(a:ℝ)/Y := by
    rw [boundary_log,boundary_log]
    field_simp
  have subEq : (log (boundary b)-log (boundary a))/log (boundary Y)=((b:ℝ)-a)/Y := by
    rw [boundary_log,boundary_log,boundary_log]
    field_simp
  have no : 0 ≤ 1-(a:ℝ)/Y := sub_nonneg.mpr ((div_le_one py).mpr (by exact_mod_cast hab.le.trans hy))
  let L : ℝ := ((69*a/1600:ℕ):ℝ)
  have lg : 0 < L := by
    have m : (26:ℝ) ≤ L := by dsimp [L]; exact_mod_cast minLog
    linarith
  have borders := interval_root_bounds alo bhi
  have error (t : ℝ) (ht : t ∈ Set.Icc (boundary a) (boundary b)) :
      D t-D (boundary a) ≤ 2/(L*(2:ℝ)^23) :=
    root_prefix root borders.1 ht.1 (ht.2.trans borders.2) lg base
  have logUp := (log_bounds (div_nonneg (sub_nonneg.mpr (show (a:ℝ) ≤ b by exact_mod_cast hab.le)) pa.le)).2
  have mass : (∑ p∈block a b,(1:ℝ)/p) ≤
      ((b:ℝ)-a)/a-(((b:ℝ)-a)/a)^2/2+(((b:ℝ)-a)/a)^3/3+2/(L*(2:ℝ)^23) := by
    have est := error (boundary b) ⟨ab,le_rfl⟩
    rw [show (∑ p∈block a b,(1:ℝ)/p) = _ from PrimeMass.bin_eq (Nat.floor_mono ab)]
    unfold D at est
    linarith only [est,logUp,ratio]
  apply le_min
  · apply le_trans _ (mul_le_mul_of_nonneg_left mass no)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨pr,low,_⟩ := (mem_block (by omega) hab.le).mp hp
    have logLow := log_le_log (by linarith : 0 < boundary a) low
    have weight : 1-log p/log (boundary Y) ≤ 1-(a:ℝ)/Y := by
      rw [←leftEq]
      gcongr
    simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_right weight (by positivity : 0 ≤ (p:ℝ)⁻¹)
  · have h := weighted_prefix_error ha ab (show 0 ≤ 2/(L*(2:ℝ)^23) by positivity) cap error
    rw [ratio,subEq] at h
    unfold block
    linarith only [h,logUp]

def massUpper (Q a b : ℕ) : ℤ :=
  let d := b-a
  let L := 69*a/1600
  (Elementary.up (Q*d) a:ℤ) - ((Q*d^2/(2*a^2):ℕ):ℤ) +
    (Elementary.up (Q*d^3) (3*a^3):ℤ) + (Elementary.up (2*Q) (L*2^23):ℤ)

private theorem round_upper (Q : ℕ) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hL : 0 < 69*a/1600) :
    let x := ((b:ℝ)-a)/a
    (Q:ℝ)*(x-x^2/2+x^3/3+2/(((69*a/1600:ℕ):ℝ)*(2:ℝ)^23)) ≤ (massUpper Q a b:ℝ) := by
  dsimp only
  let d := b-a
  have bd : (d:ℝ)=(b:ℝ)-a := Nat.cast_sub hab
  rw [←bd]
  have u := (FinePrimeMass.round_div (Q*d) a ha).2
  have v := (FinePrimeMass.round_div (Q*d^2) (2*a^2) (by positivity)).1
  have w := (FinePrimeMass.round_div (Q*d^3) (3*a^3) (by positivity)).2
  have r := (FinePrimeMass.round_div (2*Q) ((69*a/1600)*2^23) (by positivity)).2
  push_cast at u v w r
  unfold massUpper
  simp only [Int.cast_sub,Int.cast_add,Int.cast_natCast,div_eq_mul_inv,mul_inv_rev,inv_pow,mul_pow] at u v w r ⊢
  linarith only [u,v,w,r]

def weightedUpper (Q a b Y : ℕ) : ℕ :=
  let m := (massUpper Q a b).toNat
  min (Elementary.up (Elementary.up (Q*(Y-a)) Y * m) Q) (m-Q*(b-a)/Y)

theorem rounded_weighted (root : ThetaRoot) {Q a b Y : ℕ} (hQ : 0 < Q)
    (alo : 752 ≤ a) (bhi : b ≤ 1008)
    (hab : a < b) (span : b ≤ a+16) (minLog : 26 ≤ 69*a/1600) (hy : b ≤ Y) :
    (Q:ℝ)*(∑ p∈block a b,(1-Real.log p/Real.log (boundary Y))/p) ≤ weightedUpper Q a b Y := by
  let S := ∑ p∈block a b,(1-Real.log p/Real.log (boundary Y))/p
  let x := ((b:ℝ)-a)/a
  let U := x-x^2/2+x^3/3+2/(((69*a/1600:ℕ):ℝ)*(2:ℝ)^23)
  let m := (massUpper Q a b).toNat
  have ha : 0 < a := by omega
  have y : 0 < Y := by omega
  have yp : 0 < (Y:ℝ) := by exact_mod_cast y
  have qp : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have c : 0 ≤ 1-(a:ℝ)/Y := sub_nonneg.mpr ((div_le_one yp).mpr (by exact_mod_cast hab.le.trans hy))
  have r := weighted_block root alo bhi hab span minLog hy
  change S ≤ min ((1-(a:ℝ)/Y)*U) (U-((b:ℝ)-a)/Y) at r
  have envelope : (Q:ℝ)*U ≤ m := by
    apply (round_upper Q ha hab.le (by omega)).trans
    exact_mod_cast Int.self_le_toNat (massUpper Q a b)
  have rate := (FinePrimeMass.round_div (Q*(Y-a)) Y y).2
  push_cast [Nat.cast_sub (hab.le.trans hy)] at rate
  have floor := (FinePrimeMass.round_div (Q*(b-a)) Y y).1
  push_cast [Nat.cast_sub hab.le] at floor
  have first : (Q:ℝ)*S ≤ Elementary.up (Elementary.up (Q*(Y-a)) Y*m) Q := calc
    _ ≤ (1-(a:ℝ)/Y)*((Q:ℝ)*U) := by
      have h := mul_le_mul_of_nonneg_left (r.trans (min_le_left ..)) qp.le
      linarith only [h]
    _ ≤ (1-(a:ℝ)/Y)*m := mul_le_mul_of_nonneg_left envelope c
    _ ≤ (Elementary.up (Q*(Y-a)) Y:ℝ)*m/Q := by
      apply (le_div_iff₀ qp).mpr
      have rd : (1-(a:ℝ)/Y)*Q ≤ Elementary.up (Q*(Y-a)) Y := by
        apply le_trans _ rate
        field_simp
        exact le_rfl
      linarith only [mul_le_mul_of_nonneg_right rd (Nat.cast_nonneg m : 0 ≤ (m:ℝ))]
    _ ≤ _ := by simpa using (FinePrimeMass.round_div (Elementary.up (Q*(Y-a)) Y*m) Q hQ).2
  have second : (Q:ℝ)*S ≤ ((m-Q*(b-a)/Y:ℕ):ℝ) := by
    have r' := mul_le_mul_of_nonneg_left (r.trans (min_le_right ..)) qp.le
    have sub : (m:ℝ)-(Q*(b-a)/Y:ℕ) ≤ ((m-Q*(b-a)/Y:ℕ):ℝ) := by
      by_cases ord : Q*(b-a)/Y ≤ m
      · rw [Nat.cast_sub ord]
      · have ord' := (not_le.mp ord).le
        rw [Nat.sub_eq_zero_of_le ord',Nat.cast_zero]
        exact sub_nonpos.mpr (by exact_mod_cast ord')
    simp only [div_eq_mul_inv] at r' floor
    linarith only [r',envelope,floor,sub]
  unfold weightedUpper
  rw [Nat.cast_min]
  exact le_min first second

/-- Price a marked prime block with the weight cutoff in quarter-bit units. -/
theorem rounded_mark_block_score (root : ThetaRoot) {Q a b Y : ℕ} (hQ : 0 < Q)
    (alo : 752 ≤ a) (bhi : b ≤ 1008)
    (hab : a < b) (span : b ≤ a+16) (minLog : 26 ≤ 69*a/1600) (hy : b ≤ 4*Y) :
    (Q : ℝ) * (∑ p ∈ block a b, (1 - SievePointwise.score p / Y) / p) ≤ weightedUpper Q a b (4*Y) := by
  have yPos : 0 < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have twoLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have matchScore (p : ℕ) :
      SievePointwise.score p / Y = Real.log p / Real.log (boundary (4 * Y)) := by
    rw [SievePointwise.score, Real.logb, boundary_log]
    push_cast
    field_simp
    ring
  simp_rw [matchScore]
  exact rounded_weighted root hQ alo bhi hab span minLog hy

end
end OppermannP2.AdaptiveD9LocalMass
