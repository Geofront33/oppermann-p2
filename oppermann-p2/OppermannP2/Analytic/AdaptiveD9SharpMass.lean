import OppermannP2.Analytic.AdaptiveD9LocalMass
import OppermannP2.Analytic.ExplicitChebyshevTail

/-! Use the explicit square-root estimate to price the D4 columns with
prime arguments above the finite Büthe range. -/

namespace OppermannP2.AdaptiveD9SharpMass

open Finset Real MeasureTheory LegendreP2
open LegendreP2.DusartReduction
open LegendreP2.DyadicPrimeMass (log_bounds)
open FinePrimeMass (boundary boundary_log block mem_block block_geometry)
open private weighted_prefix_error from OppermannP2.Analytic.AdaptiveD9LocalMass
open private FinePrimeMass.round_div from OppermannP2.Analytic.PrimeMass
open private ExplicitChebyshevTail.theta_error_from_psi ExplicitChebyshevTail.power_div_exp_le
  from OppermannP2.Analytic.ExplicitChebyshevTail

noncomputable section

set_option Elab.async false
set_option maxRecDepth 8192

/-- The stronger coefficient is only needed above `2^63`. -/
def StrongTheta : Prop := ∀ x : ℝ, (2:ℝ)^63 ≤ x →
  |Chebyshev.theta x-x| ≤ x/(log x)^4

theorem strong_theta_of_psi
    (psi : ∀ x : ℝ, (2:ℝ)^63 ≤ x →
      |Chebyshev.psi x-x| ≤ sqrt x*(log x)^2/(8*π)) : StrongTheta := by
  intro x hx
  have x1 := (by norm_num : (1:ℝ) < 2^63).trans_le hx
  have xp := zero_lt_one.trans x1
  let L := log x
  have above : 43 ≤ L := by
    have lg := log_le_log (by positivity : (0:ℝ) < 2^63) hx
    rw [log_pow] at lg
    norm_num at lg
    dsimp [L]
    linarith only [lg,log_two_gt_d9]
  have lp : 0 < L := by linarith
  have piBound : (24:ℝ) ≤ 8*π := by linarith only [pi_gt_d2]
  have first : |Chebyshev.psi x-x| ≤ (1/24:ℝ)*sqrt x*L^2 := by
    apply (psi x hx).trans
    calc
      _ ≤ sqrt x*L^2/24 := div_le_div_of_nonneg_left (by positivity) (by norm_num) piBound
      _ = _ := by ring
  have alt : 2*sqrt x*L ≤ (2/43:ℝ)*sqrt x*L^2 := by
    have mul := mul_le_mul_of_nonneg_right above (show 0 ≤ sqrt x*L by positivity)
    linarith only [mul]
  have err : |Chebyshev.theta x-x| ≤ (1/10:ℝ)*sqrt x*L^2 := by
    have b := ExplicitChebyshevTail.theta_error_from_psi x1.le first
    change _ ≤ (1/24:ℝ)*sqrt x*L^2 + 2*sqrt x*L at b
    linarith only [b,alt,show 0 ≤ sqrt x*L^2 by positivity]
  have monotone := ExplicitChebyshevTail.power_div_exp_le (n:=6) (rate:=(1/2:ℝ)) (L₀:=43)
    (by norm_num) above (by norm_num)
  have e21 : (2.7182818283:ℝ)^21 ≤ exp 21 := calc
    _ ≤ (exp 1)^21 := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 21
    _ = _ := by rw [←exp_nat_mul]; norm_num
  have e : (2.7182818283:ℝ)^21 ≤ exp ((1/2:ℝ)*43) :=
    e21.trans (exp_le_exp.mpr (by norm_num))
  have budget : (43:ℝ)^6/exp ((1/2:ℝ)*43) ≤ 10 :=
    (div_le_div_of_nonneg_left (by positivity) (by norm_num) e).trans (by norm_num)
  have envelope := (div_le_iff₀ (exp_pos _)).mp (monotone.trans budget)
  have root : exp ((1/2:ℝ)*L) = sqrt x := by
    rw [sqrt_eq_rpow,rpow_def_of_pos xp]
    congr 1
    dsimp [L]
    ring
  rw [root] at envelope
  apply (le_div_iff₀ (pow_pos lp 4)).mpr
  calc
    _ ≤ ((1/10:ℝ)*sqrt x*L^2)*L^4 := mul_le_mul_of_nonneg_right err (by positivity)
    _ = sqrt x*(L^6/10) := by ring
    _ ≤ sqrt x*sqrt x := mul_le_mul_of_nonneg_left (by linarith only [envelope]) (sqrt_nonneg x)
    _ = x := Real.mul_self_sqrt xp.le

private theorem endpoint_pos (strong : StrongTheta) {L t : ℝ} (ht : (2:ℝ)^63 ≤ t) (hl : 0<L) (hlog : L≤log t) :
    |g t*E t| ≤ 1/L^5 := by
  have tp : 0<t := (by norm_num : (0:ℝ) < 2^63).trans_le ht
  have lp : 0<log t := by linarith
  have pos : 0<L := by linarith
  rw [abs_mul,abs_of_nonneg (by unfold g; positivity : 0≤g t)]
  calc
    _ ≤ g t*(t/log t^4) := mul_le_mul_of_nonneg_left (strong t ht) (by unfold g; positivity)
    _ = 1/log t^5 := by unfold g; field_simp
    _ ≤ _ := by gcongr

private theorem kernel_bound (strong : StrongTheta) {L t : ℝ} (ht : (2:ℝ)^63 ≤ t) (hl : 26≤L) (hlog : L≤log t) :
    |kernel t*E t| ≤ (2/L^5)*t⁻¹ := by
  have tp : 0<t := (by norm_num : (0:ℝ) < 2^63).trans_le ht
  have lp : 0<log t := by linarith
  have pos : 0<L := by linarith
  have kp : 0≤kernel t := by unfold kernel; positivity
  rw [abs_mul,abs_of_nonneg kp]
  calc
    _ ≤ kernel t*(t/log t^4) := mul_le_mul_of_nonneg_left (strong t ht) kp
    _ ≤ (2*log t/(t^2*log t^2))*(t/log t^4) := by
      unfold kernel
      gcongr
      linarith
    _ = (2/log t^5)*t⁻¹ := by field_simp
    _ ≤ _ := by gcongr

/-- The actual reciprocal-prime sum minus the logarithmic integral on
(a,b]. The allowance includes both endpoints and the entire integral. -/
private theorem short_reciprocal (strong : StrongTheta) {a b L : ℝ}
    (ha : (2:ℝ)^63 ≤ a) (hab : a≤b) (hl : 26≤L) (hlog : L≤log a)
    (width : log (b/a)≤0.7) : |D b-D a|≤4/L^5 := by
  have a1 : 1 < a := (by norm_num : (1:ℝ) < 2^63).trans_le ha
  have pa : 0<a := zero_lt_one.trans a1
  have pb := pa.trans_le hab
  have lpos : 0<L := by linarith
  have bound (t : ℝ) (ht : t∈Set.Icc a b) : L≤log t := hlog.trans (log_le_log pa ht.1)
  have cont : ContinuousOn kernel (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have tp := pa.trans_le ht.1
    have lp : 0<log t := by linarith [bound t ht]
    unfold kernel
    fun_prop (disch := positivity)
  have intr : IntervalIntegrable (fun t => kernel t*E t) volume a b :=
    (Chebyshev.theta_mono.intervalIntegrable.sub (continuous_id.intervalIntegrable a b)).continuousOn_mul cont
  have invcont : ContinuousOn (fun t : ℝ => (2/L^5)*t⁻¹) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have tp := pa.trans_le ht.1
    fun_prop (disch := positivity)
  have main : |∫ t in a..b,kernel t*E t| ≤ (2/L^5)*0.7 := calc
    _ ≤ ∫ t in a..b,|kernel t*E t| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ t in a..b,(2/L^5)*t⁻¹ := by
      apply intervalIntegral.integral_mono_on hab intr.abs invcont.intervalIntegrable
      exact fun t ht => kernel_bound strong (ha.trans ht.1) hl (bound t ht)
    _ = (2/L^5)*log (b/a) := by
      rw [intervalIntegral.integral_const_mul,integral_inv (Set.notMem_uIcc_of_lt pa pb)]
    _ ≤ _ := mul_le_mul_of_nonneg_left width (by positivity)
  rw [difference (by linarith) hab]
  calc
    _ ≤ |g b*E b-g a*E a|+|∫ t in a..b,kernel t*E t| := abs_add_le .. 
    _ ≤ (1/L^5+1/L^5)+(2/L^5)*0.7 := by
      apply add_le_add _ main
      exact (abs_sub _ _).trans (add_le_add (endpoint_pos strong (ha.trans hab) lpos (hlog.trans (log_le_log pa hab)))
        (endpoint_pos strong ha lpos hlog))
    _ ≤ _ := by field_simp; norm_num

theorem weighted_block (strong : StrongTheta) {a b Y : ℕ}
    (alo : 1008 ≤ a) (hab : a < b) (span : b ≤ a+16)
    (minLog : 26 ≤ 69*a/1600) (hy : b ≤ Y) :
    let x := ((b:ℝ)-a)/a
    let U := x-x^2/2+x^3/3+4/((69*a/1600:ℕ):ℝ)^5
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
  have low : (2:ℝ)^63 ≤ boundary a := by
    rw [boundary,←Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h : (1008:ℝ) ≤ a := by exact_mod_cast alo
    linarith
  have error (t : ℝ) (ht : t ∈ Set.Icc (boundary a) (boundary b)) :
      D t-D (boundary a) ≤ 4/L^5 := by
    have ap : 0 < boundary a := by linarith only [ha]
    have width := (log_le_log (div_pos (ap.trans_le ht.1) ap)
      (div_le_div_of_nonneg_right ht.2 ap.le)).trans short
    exact (abs_le.mp (short_reciprocal strong low ht.1 (by exact_mod_cast minLog) base width)).2
  have logUp := (log_bounds (div_nonneg (sub_nonneg.mpr (show (a:ℝ) ≤ b by exact_mod_cast hab.le)) pa.le)).2
  have mass : (∑ p∈block a b,(1:ℝ)/p) ≤
      ((b:ℝ)-a)/a-(((b:ℝ)-a)/a)^2/2+(((b:ℝ)-a)/a)^3/3+4/L^5 := by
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
  · have h := weighted_prefix_error ha ab (show 0 ≤ 4/L^5 by positivity) cap error
    rw [ratio,subEq] at h
    unfold block
    linarith only [h,logUp]

def massUpper (Q a b : ℕ) : ℤ :=
  let d := b-a
  let L := 69*a/1600
  (Elementary.up (Q*d) a:ℤ) - ((Q*d^2/(2*a^2):ℕ):ℤ) +
    (Elementary.up (Q*d^3) (3*a^3):ℤ) + (Elementary.up (4*Q) (L^5):ℤ)

private theorem round_upper (Q : ℕ) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hL : 0 < 69*a/1600) :
    let x := ((b:ℝ)-a)/a
    (Q:ℝ)*(x-x^2/2+x^3/3+4/((69*a/1600:ℕ):ℝ)^5) ≤ (massUpper Q a b:ℝ) := by
  dsimp only
  let d := b-a
  have bd : (d:ℝ)=(b:ℝ)-a := Nat.cast_sub hab
  rw [←bd]
  have u := (FinePrimeMass.round_div (Q*d) a ha).2
  have v := (FinePrimeMass.round_div (Q*d^2) (2*a^2) (by positivity)).1
  have w := (FinePrimeMass.round_div (Q*d^3) (3*a^3) (by positivity)).2
  have r := (FinePrimeMass.round_div (4*Q) ((69*a/1600)^5) (by positivity)).2
  push_cast at u v w r
  unfold massUpper
  simp only [Int.cast_sub,Int.cast_add,Int.cast_natCast,div_eq_mul_inv,mul_inv_rev,inv_pow,mul_pow] at u v w r ⊢
  linarith only [u,v,w,r]

def weightedUpper (Q a b Y : ℕ) : ℕ :=
  let m := (massUpper Q a b).toNat
  min (Elementary.up (Elementary.up (Q*(Y-a)) Y * m) Q) (m-Q*(b-a)/Y)

theorem rounded_weighted (strong : StrongTheta) {Q a b Y : ℕ} (hQ : 0 < Q)
    (alo : 1008 ≤ a)
    (hab : a < b) (span : b ≤ a+16) (minLog : 26 ≤ 69*a/1600) (hy : b ≤ Y) :
    (Q:ℝ)*(∑ p∈block a b,(1-Real.log p/Real.log (boundary Y))/p) ≤ weightedUpper Q a b Y := by
  let S := ∑ p∈block a b,(1-Real.log p/Real.log (boundary Y))/p
  let x := ((b:ℝ)-a)/a
  let U := x-x^2/2+x^3/3+4/((69*a/1600:ℕ):ℝ)^5
  let m := (massUpper Q a b).toNat
  have ha : 0 < a := by omega
  have y : 0 < Y := by omega
  have yp : 0 < (Y:ℝ) := by exact_mod_cast y
  have qp : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have c : 0 ≤ 1-(a:ℝ)/Y := sub_nonneg.mpr ((div_le_one yp).mpr (by exact_mod_cast hab.le.trans hy))
  have r := weighted_block strong alo hab span minLog hy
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
theorem rounded_mark_block_score (strong : StrongTheta) {Q a b Y : ℕ} (hQ : 0 < Q)
    (alo : 1008 ≤ a)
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
  exact rounded_weighted strong hQ alo hab span minLog hy


end
end OppermannP2.AdaptiveD9SharpMass
