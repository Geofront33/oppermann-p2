module

public import LegendreP2.DusartThetaRanges
public import LegendreP2.DyadicBlockCoefficients
public import LegendreP2.DyadicPrimeMass

@[expose] public section

namespace LegendreP2.DyadicPrimeMass
open Finset Real MeasureTheory DusartReduction
noncomputable section

/-- The right endpoint and the integral share the same one-sided error.
Integration of the positive kernel cancels the right-endpoint factor. -/
theorem signed_mass_error {a b M : ℝ} (start : 1<a) (ab : a≤b)
    (err : ∀t∈Set.Icc a b, -M≤E t ∧ E t≤0) : |D b-D a|≤M*g a := by
  have pa : 0<a:=by linarith
  have ker (t : ℝ) (ht : t∈Set.Icc a b) : 0≤kernel t := by
    have lt:=log_pos (start.trans_le ht.1);unfold kernel;positivity
  have gp (t : ℝ) (ht : a≤t) : 0≤g t := by
    have lt:=log_pos (start.trans_le ht);have pt:=pa.trans_le ht;unfold g;positivity
  have cont : ContinuousOn kernel (Set.uIcc a b) := by
    rw [Set.uIcc_of_le ab];intro t ht
    have pt:=pa.trans_le ht.1;have lt:=log_pos (start.trans_le ht.1)
    unfold kernel;fun_prop (disch := positivity)
  have int : IntervalIntegrable (fun t=>kernel t*E t) volume a b :=
    (Chebyshev.theta_mono.intervalIntegrable.sub (continuous_id.intervalIntegrable a b)).continuousOn_mul cont
  have prim (t : ℝ) (ht : t∈Set.uIcc a b) : HasDerivAt (fun x=> -g x) (kernel t) t := by
    rw [Set.uIcc_of_le ab] at ht
    have pt:=pa.trans_le ht.1;have lt:=log_pos (start.trans_le ht.1)
    apply (((((hasDerivAt_id t).mul (Real.hasDerivAt_log pt.ne')).inv (mul_ne_zero pt.ne' lt.ne'))).neg).congr_deriv
    unfold kernel;simp [id_eq];field_simp;ring
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt prim cont.intervalIntegrable
  have low : (∫t in a..b,kernel t*(-M))≤∫t in a..b,kernel t*E t :=
    intervalIntegral.integral_mono_on ab (cont.mul continuousOn_const).intervalIntegrable int
      (fun t ht=>mul_le_mul_of_nonneg_left (err t ht).1 (ker t ht))
  rw [intervalIntegral.integral_mul_const,integral] at low
  have high : (∫t in a..b,kernel t*E t)≤0 := by
    simpa using intervalIntegral.integral_mono_on ab int (intervalIntegrable_const (c:=(0:ℝ)))
      (fun t ht=>mul_nonpos_of_nonneg_of_nonpos (ker t ht) (err t ht).2)
  have left := err a ⟨le_rfl,ab⟩
  have right := err b ⟨ab,le_rfl⟩
  rw [difference start ab,abs_le]
  constructor <;> nlinarith only [low,high,
    mul_le_mul_of_nonneg_left left.1 (gp a le_rfl), mul_le_mul_of_nonneg_left left.2 (gp a le_rfl),
    mul_le_mul_of_nonneg_left right.1 (gp b ab),mul_le_mul_of_nonneg_left right.2 (gp b ab)]

private theorem edge_mono {a b : ℕ} (h : a≤b) : boundary a≤boundary b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num))

/-- The actual quarter-bit endpoints in the range of Büthe's Theorem 2.
The denominator is an integer power usable directly in a fixed-point witness. -/
theorem buthe_quarter_error (buthe : ButheTheta2) {k : ℕ} (lower : 88≤k) (upper : k+1≤248) :
    |D (boundary (k+1))-D (boundary k)|≤13/((k:ℝ)*(2:ℝ)^(k/8)) := by
  let a:=boundary k
  let b:=boundary (k+1)
  have mono : a≤b:=edge_mono (Nat.le_succ k)
  have small : 1423≤a := by
    refine le_trans ?_ (edge_mono lower)
    norm_num [boundary,show (88:ℝ)/4=(22:ℕ) by norm_num,rpow_natCast]
  have large : b≤10^19 := by
    refine (edge_mono upper).trans ?_
    norm_num [boundary,show (248:ℝ)/4=(62:ℕ) by norm_num,rpow_natCast]
  have signed (t : ℝ) (ht : t∈Set.Icc a b) : -(1.95*√b)≤E t ∧ E t≤0 := by
    have one:=buthe.1 t (small.trans ht.1) (ht.2.trans large)
    have two:=buthe.2 t (by linarith only [small,ht.1]) (ht.2.trans large)
    have root:=Real.sqrt_le_sqrt ht.2
    unfold E;constructor <;> linarith only [one,two,root,Real.sqrt_nonneg t]
  have ab := signed_mass_error (by linarith : 1<a) mono signed
  have pa : 0<a:=by linarith
  have lk : (0.69:ℝ)*k/4≤log a := by
    rw [show log a=(k:ℝ)/4*log 2 from boundary_log k]
    nlinarith only [mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) k),Nat.cast_nonneg (α:=ℝ) k]
  have pk : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have lpos := log_pos (by linarith : 1<a)
  have pw : 0<(2:ℝ)^(k/8):=by positivity
  have root (j : ℕ) : √(boundary j)=(2:ℝ)^((j:ℝ)/8) := by
    rw [sqrt_eq_rpow,boundary,←rpow_mul (by norm_num : 0≤(2:ℝ))]
    congr 1;ring
  have half : (2:ℝ)^(k/8)≤√a := by
    rw [show √a=(2:ℝ)^((k:ℝ)/8) from root k,←Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<8)).mpr
    exact_mod_cast Nat.div_mul_le_self k 8
  have step : (2:ℝ)^(1/8:ℝ) ≤ 1.1 := by
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num) (by decide : 8≠0)).mp
    rw [←Real.rpow_mul_natCast (by norm_num : 0≤(2:ℝ))];norm_num
  have rb : √b≤1.1*√a := by
    rw [show √b=(2:ℝ)^(((k+1:ℕ):ℝ)/8) from root _,show √a=(2:ℝ)^((k:ℝ)/8) from root k]
    push_cast
    rw [add_div,rpow_add (by norm_num : 0<(2:ℝ)),mul_comm]
    gcongr
  apply ab.trans
  unfold g
  rw [←div_eq_mul_inv]
  apply (div_le_div_iff₀ (mul_pos pa lpos) (mul_pos pk pw)).mpr
  have den := mul_le_mul_of_nonneg_left lk pa.le
  have prod := mul_le_mul rb half (le_of_lt pw) (by positivity)
  rw [mul_assoc,Real.mul_self_sqrt pa.le] at prod
  nlinarith only [mul_le_mul_of_nonneg_right prod pk.le,den,mul_nonneg pa.le pk.le]

/-- Both directed bounds for the actual Rosser prime block. -/
theorem buthe_block_bounds (buthe : ButheTheta2) {k : ℕ} (lower : 88≤k) (upper : k+1≤248) :
    let u := 1/(k:ℝ)
    let e := 13/((k:ℝ)*(2:ℝ)^(k/8))
    let mass := ∑p∈DyadicBlockMachine.blockPrimes (k+1),(p:ℝ)⁻¹
    u-u^2/2-e≤mass ∧ mass≤u-u^2/2+u^3/3+e := by
  dsimp only
  have er:=abs_le.mp (buthe_quarter_error buthe lower upper)
  have pk : 0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have l2:=log_pos (by norm_num : (1:ℝ)<2)
  have ratio : log (log (boundary (k+1)))-log (log (boundary k))=log (1+1/(k:ℝ)) := by
    rw [boundary_log,boundary_log,←Real.log_div (by positivity) (by positivity)]
    congr 1;push_cast;field_simp
  have ls:=log_bounds (show 0≤1/(k:ℝ) by positivity)
  rw [DyadicBlockMachine.block_eq_dyadic (by omega : 4<k)]
  simp only [←one_div,block,PrimeMass.bin_eq (Nat.floor_mono (edge_mono (Nat.le_succ k)))]
  unfold D at er
  constructor <;> linarith only [er.1,er.2,ls.1,ls.2,ratio]

end
end LegendreP2.DyadicPrimeMass
