import OppermannP2.Analytic.SchoenfeldBJSTail
import OppermannP2.Analytic.SchoenfeldShortIntegrated
import OppermannP2.Analytic.JointDusartCutpoints

/-! A two-sided anchored reciprocal-prime estimate for the implicit sieve. -/

namespace OppermannP2.SchoenfeldUpstream

open Real Chebyshev MeasureTheory LegendreP2 DusartReduction Cutpoints
open private areaPrimitive areaDensity area_derivative kernel_continuous
  from OppermannP2.Analytic.SchoenfeldGreavesNoPsi
open private integrated_theta_abs radiusDensity right_lower_cap_decreases
  from OppermannP2.Analytic.SchoenfeldShortIntegrated
open private logC sqrtC left_le from OppermannP2.Analytic.SchoenfeldBJSTail

noncomputable section

set_option maxRecDepth 6000

private abbrev splice : ℝ := (2:ℝ)^28

abbrev JointCompactDeviation : Prop :=
  ∀ x : ℝ, (2:ℝ)^25 ≤ x → x ≤ (2:ℝ)^28 → |D x-D ((2:ℝ)^25)| ≤ 0.00005

abbrev JointCompactExit : Prop :=
  |D ((2:ℝ)^28)-D ((2:ℝ)^25)| ≤ 0.000016

private theorem integrated_area_cap {a b : ℝ} (ha : 1<a) (ab : a≤b) :
    (∫ t in a..b,kernel t*sqrt t) ≤ areaPrimitive a := by
  have uc {t : ℝ} (ht : t ∈ Set.uIcc a b) : 1<t := by
    rw [Set.uIcc_of_le ab] at ht
    exact ha.trans_le ht.1
  have co : ContinuousOn areaDensity (Set.uIcc a b) := by
    intro t ht
    have tp : 0<t := by linarith only [uc ht]
    have lp := log_pos (uc ht)
    unfold areaDensity
    fun_prop (disch := positivity)
  have exactArea := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun t => -areaPrimitive t) (f':=areaDensity) (a:=a) (b:=b)
    (fun _ ht => area_derivative (uc ht)) co.intervalIntegrable
  have below : (∫ t in a..b,kernel t*sqrt t) ≤ (∫ t in a..b,areaDensity t) := by
    apply intervalIntegral.integral_mono_on ab
      ((kernel_continuous ha ab).mul continuous_sqrt.continuousOn).intervalIntegrable
      co.intervalIntegrable
    intro t ht
    have t1 : 1<t := ha.trans_le ht.1
    have tp : 0<t := zero_lt_one.trans t1
    have lp := log_pos t1
    have sp := sqrt_pos.mpr tp
    change kernel t*sqrt t ≤ areaDensity t
    rw [show kernel t*sqrt t = (1+log t)/(t*sqrt t*(log t)^2) by
      unfold kernel
      field_simp [tp.ne',lp.ne',sp.ne']
      nlinarith only [sq_sqrt tp.le]]
    unfold areaDensity
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [exactArea] at below
  exact below.trans (by unfold areaPrimitive; linarith only
    [show 0≤2/(sqrt b*log b) by have := log_pos (ha.trans_le ab); positivity])

private theorem theta_splice_le : theta splice ≤ splice := by
  have far : splice ≤ (268437139:ℝ) := by norm_num
  have upper := CompactThetaCount.compact0141_3_valid.1.2
  exact (theta_mono far).trans (upper.trans (by norm_num
    [splice,CompactThetaCount.compact0141_3,ExplicitChebyshevButhe.logDen]))

theorem reciprocal_abs_from_splice (rh : RiemannHypothesis) {b : ℝ}
    (hb : (2:ℝ)^28 ≤ b) : |D b-D ((2:ℝ)^28)| ≤ 0.0000672 := by
  have c1 : 1<splice := by norm_num
  have logLo : (19.407:ℝ) ≤ log splice := logC.1
  have logHi : log splice ≤ (19.409:ℝ) := logC.2
  have cp := log_pos c1
  have nonpositive : g splice*E splice ≤ 0 := by
    unfold E g
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr theta_splice_le)
  have right : -(g b*E b) ≤ 0.0000537 := by
    apply (left_le rh hb (SchoenfeldUpstream.prime_power_cap rh
      ((by norm_num : (2:ℝ)^25 ≤ splice).trans hb))).trans
    apply (right_lower_cap_decreases ((by norm_num : (2:ℝ)^25 ≤ splice)) hb).trans
    rw [show sqrt splice=16384 from sqrtC]
    have inv := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ)<19.407) logLo
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<16384)).mpr
    linarith only [inv,logHi]
  have kernelBound : |∫ t in splice..b,kernel t*E t| ≤ 0.0000135 := by
    have earlier : (2:ℝ)^25 ≤ splice := by norm_num
    have upper := (integrated_theta_abs rh earlier hb).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (integrated_area_cap c1 hb) (by norm_num : (0:ℝ)≤2.0825)))
    unfold radiusDensity areaPrimitive at upper
    rw [show sqrt splice=16384 from sqrtC] at upper
    have l2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤19.407) logLo 2
    refine upper.trans (add_le_add ?_ ?_ |>.trans (by norm_num :
      (0.11:ℝ)*(1+19.409)/(16384*19.407^2) + 2.0825*(2/(16384*19.407)) ≤ 0.0000135))
    · have first := div_le_div_of_nonneg_right (show (0.11:ℝ)*(1+log splice) ≤ 0.11*(1+19.409) by
        linarith only [logHi]) (by positivity : (0:ℝ)≤16384*(log splice)^2)
      have next := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤0.11*(1+19.409))
        (by norm_num : (0:ℝ)<16384*19.407^2) (mul_le_mul_of_nonneg_left l2 (by norm_num : (0:ℝ)≤16384))
      exact (by convert first.trans next using 1; ring)
    · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num)
        (by norm_num) (mul_le_mul_of_nonneg_left logLo (by norm_num))) (by norm_num)
  have eq := difference c1 hb
  refine abs_le.mpr ⟨?_, (bjs_reciprocal_from_compact_anchor rh hb).trans (by norm_num)⟩
  change -0.0000672 ≤ D b-D splice
  rw [eq,sub_eq_add_neg]
  calc
    (-0.0000672:ℝ) = (-0.0000537+0)+(-0.0000135) := by norm_num
    _ ≤ _ := add_le_add (add_le_add (neg_le.mp right) (neg_nonneg.mpr nonpositive)) (abs_le.mp kernelBound).1

theorem joint_centered_reciprocal (compact : JointCompactDeviation) (anchor : JointCompactExit)
    {x : ℝ} (hx : (2:ℝ)^25 ≤ x) : |D x-D ((2:ℝ)^25)| < 1/12001 := by
  rcases le_or_gt x ((2:ℝ)^28) with early | late
  · exact (compact x hx early).trans_lt (by norm_num)
  · rw [show D x-D ((2:ℝ)^25) = (D x-D ((2:ℝ)^28))+(D ((2:ℝ)^28)-D ((2:ℝ)^25)) by ring]
    exact (abs_add_le _ _).trans_lt ((add_le_add
      (reciprocal_abs_from_splice TailPrimeInputsRH.rh late.le) anchor).trans_lt (by norm_num))

theorem joint_mass_edge (compact : JointCompactDeviation) (anchor : JointCompactExit)
    {u : ℝ} (hu : 3200 ≤ u) : |Cutpoints.mass (2^25) ⌊edge u⌋₊ - target u| < 1/12001 := by
  have base : edge 3200 = ((2:ℕ)^25:ℕ) := by
    norm_num [edge, show (3200:ℝ)/128=(25:ℕ) by norm_num, Real.rpow_natCast]
  have e : edge 3200 ≤ edge u := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
    (div_le_div_of_nonneg_right hu (by norm_num))
  have eq : Real.log (Real.log (edge u)) - Real.log (Real.log (edge 3200)) = target u := by
    have edgeLog (v : ℝ) : Real.log (edge v)=v/128*Real.log 2 := Real.log_rpow (by norm_num) _
    rw [edgeLog,edgeLog,← Real.log_div (by positivity) (by positivity)]
    unfold target
    congr 1
    field_simp
  rw [←eq,base]
  have h := joint_centered_reciprocal compact anchor (x:=edge u) (by simpa only [base,Nat.cast_pow,Nat.cast_ofNat] using e)
  rw [show (2:ℝ)^25=((2^25:ℕ):ℝ) by norm_cast] at h
  unfold D at h
  rw [Nat.floor_natCast] at h
  change |(cumulative ⌊edge u⌋₊ - cumulative (2^25)) -
      (log (log (edge u)) - log (log ((2^25:ℕ):ℝ)))| < 1/12001
  rw [sub_sub_sub_comm]
  exact h

end

#print axioms reciprocal_abs_from_splice
#print axioms joint_mass_edge

end OppermannP2.SchoenfeldUpstream
