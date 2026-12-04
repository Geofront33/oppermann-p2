module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic

@[expose] public section

namespace LegendreP2.ExceptionalMean
open Real Set
noncomputable section

private def aux (x : ℝ) := x/log x
private def slope (x : ℝ) := (log x-1)/(log x)^2

private theorem log8 {x : ℝ} (h : 8≤x) : 2≤log x := by
  have m := Real.log_le_log (by norm_num : (0:ℝ)<8) h
  rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow] at m
  norm_num at m
  linarith only [Real.log_two_gt_d9,m]

private theorem diff {x : ℝ} (h : 8≤x) : HasDerivAt aux (slope x) x := by
  have xp : 0<x := by linarith
  have lp : 0<log x := by linarith only [log8 h]
  apply ((hasDerivAt_id x).div (hasDerivAt_log xp.ne') lp.ne').congr_deriv
  unfold slope; simp [id_eq,xp.ne']

private theorem slope_antitone {a b : ℝ} (ha : 8≤a) (hb : a≤b) : slope b≤slope a := by
  have la := log8 ha
  have lb := Real.log_le_log (by linarith : 0<a) hb
  have p : 0<log a := by linarith
  have q : 0<log b := by linarith
  unfold slope
  apply (div_le_div_iff₀ (sq_pos_of_pos q) (sq_pos_of_pos p)).mpr
  have uv := mul_le_mul (by linarith : 1≤log a-1) (by linarith : 1≤log b-1) zero_le_one (by linarith)
  nlinarith only [mul_nonneg (sub_nonneg.mpr lb) (show 0≤log a*log b-log a-log b by nlinarith only [uv])]

private theorem secants {a b : ℝ} (ha : 8≤a) (lt : a<b) :
    slope b*(b-a) ≤ aux b-aux a ∧ aux b-aux a ≤ slope a*(b-a) := by
  obtain ⟨c,hc,d⟩ := exists_hasDerivAt_eq_slope aux slope lt
    (fun x hx => (diff (ha.trans hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => diff (ha.trans hx.1.le))
  have lower := slope_antitone (ha.trans hc.1.le) hc.2.le
  have upper := slope_antitone ha hc.1.le
  rw [d] at lower upper
  exact ⟨(le_div_iff₀ (sub_pos.mpr lt)).mp lower,(div_le_iff₀ (sub_pos.mpr lt)).mp upper⟩

/-- Tangent bound for x/log x on [8,∞), with either ordering of the arguments. -/
theorem prime_count_tangent {m a : ℝ} (hm : 8≤m) (ha : 8≤a) :
    m/log m ≤ (log a-1)/(log a)^2*m + a/(log a)^2 := by
  have lp : 0<log a := by linarith only [log8 ha]
  have lin : aux m-aux a≤slope a*(m-a) := by
    rcases lt_trichotomy a m with lt|rfl|lt
    · exact (secants ha lt).2
    · simp
    · linarith only [(secants hm lt).1]
  have eqn : aux a+slope a*(m-a)=(log a-1)/(log a)^2*m+a/(log a)^2 := by
    dsimp [aux,slope]; field_simp; ring
  rw [←eqn]; change aux m≤_; linarith only [lin]

private theorem log_scale_const : log (33.334:ℝ) ≤ 3.507 := by
  apply (log_le_iff_le_exp (by norm_num)).mpr
  have h := Real.sum_le_exp_of_nonneg (x:=3.507) (by norm_num) 15
  norm_num [Finset.sum_range_succ,Nat.factorial_succ] at h
  linarith

/-- Bounds the Montgomery–Vaughan count after weighting each prime by
2 log(n+2), including the enlargement of an exterior segment to length 8. -/
theorem exterior_tangent {n h s : ℝ} (hn : (2:ℝ)^218≤n) (hh : 0.36*n≤h) (hs : 0≤s) :
    4*log (n+2)*(max 8 s)/log (max 8 s) ≤ 4.068*s+0.002314*h := by
  let a := 0.03*n
  let w := log a
  let l := log (n+2)
  let m := max 8 s
  have big : (1000000000:ℝ)≤n := (by norm_num : (1000000000:ℝ)≤2^218).trans hn
  have ap : 8≤a := by dsimp [a]; linarith only [big]
  have az : 0<a := by linarith
  have np : 0<n+2 := by linarith only [big]
  have l0 : 0≤l := Real.log_nonneg (by linarith only [big])
  have m8 : 8≤m := le_max_left ..
  have mp : 0≤m := by linarith
  have sup : m≤s+8 := max_le (by linarith) (by linarith)
  have upper : l≤w+3.507 := by
    have bound : n+2≤a*33.334 := by dsimp [a]; linarith only [big]
    have z := Real.log_le_log np bound
    rw [Real.log_mul az.ne' (by norm_num)] at z
    exact z.trans (add_le_add le_rfl log_scale_const)
  have wb : 147.5≤w := by
    have logn := Real.log_le_log (by positivity : (0:ℝ)<2^218) (hn.trans (by linarith : n≤n+2))
    rw [Real.log_pow] at logn
    change 218*log 2≤l at logn
    linarith only [Real.log_two_gt_d9,logn,upper]
  have wz : 0<w := by linarith only [wb]
  have sc : 4*l*((w-1)/w^2) ≤ 4.068 := by
    rw [←mul_div_assoc]; apply (div_le_iff₀ (sq_pos_of_pos wz)).mpr
    have a₁ := mul_le_mul_of_nonneg_right upper (by linarith only [wb] : 0≤w-1)
    nlinarith only [a₁,mul_nonneg wz.le (sub_nonneg.mpr wb)]
  have off : 4*l/w^2≤0.0277644 := by
    apply (div_le_iff₀ (sq_pos_of_pos wz)).mpr
    nlinarith only [upper,wb,mul_nonneg wz.le (sub_nonneg.mpr wb)]
  have tangent := mul_le_mul_of_nonneg_left (prime_count_tangent m8 ap) (mul_nonneg (by norm_num : (0:ℝ)≤4) l0)
  have lin := (mul_le_mul_of_nonneg_right sc mp).trans (mul_le_mul_of_nonneg_left sup (by norm_num : (0:ℝ)≤4.068))
  have constant := mul_le_mul_of_nonneg_right off az.le
  change 4*l*(m/log m) ≤ 4*l*((w-1)/w^2*m+a/w^2) at tangent
  change 4*l*m/log m≤_
  rw [mul_div_assoc]
  have algebra : 4*l*((w-1)/w^2*m+a/w^2)= (4*l*((w-1)/w^2))*m+(4*l/w^2)*a := by ring
  rw [algebra] at tangent
  have combined := tangent.trans (add_le_add lin constant)
  dsimp only [a] at combined
  linarith only [combined,big,hh]

end
end LegendreP2.ExceptionalMean
