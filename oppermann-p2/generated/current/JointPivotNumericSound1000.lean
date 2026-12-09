import JointPivotNumeric1000
import JointPivotColumnBand1000

/-! Transfer the rational endpoint quotes to the physical loss cells. -/

namespace OppermannP2.JointPivotNumeric1000

open Finset Real
open LegendreP2.DyadicPrimeMass (Theta4)
open TentTailCount (logReference)
open TailHeight (height2)
open OppermannP2.ScoreSieveDirectedTranscendentals (rationalCeil rationalCeil_sound expUpper_sound log_bounds)
open JointPivotPrimeMass (innerTop intervalError intervalError_antitone)
open private integralRadius from OppermannP2.Analytic.ExplicitPrimeEstimates
open scoped Classical

noncomputable section

theorem le_rounded {x : ℝ} {q : ℚ} (x0 : 0 ≤ x) (h : x ≤ (q:ℝ)) : x ≤ (rounded q:ℝ) := by
  have q0 := Rat.cast_nonneg.mp (x0.trans h)
  exact h.trans (by simpa [rounded] using rationalCeil_sound (scale:=scale) (by decide) q0)

theorem upper_log_sound {q : ℚ} (q1 : 1 ≤ q) : log (q:ℝ) ≤ (upperLog q:ℝ) := by
  have r : (2:ℚ)^logReduce q ≤ q := by
    unfold logReduce
    split_ifs <;> norm_num at * <;> linarith
  exact le_rounded (log_nonneg (by exact_mod_cast q1)) (log_bounds q (logReduce q) 14 r).2

theorem upper_exp_sound (q : ℚ) (steps : ℕ) :
    exp (q:ℝ) ≤ (upperExp q steps:ℝ) := by
  have domain : |q| ≤ (2:ℚ)^(expSteps q steps) := by
    unfold expSteps
    split
    · assumption
    · exact (Nat.le_ceil |q|).trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=⌈|q|⌉₊)).le)
  have h : |q/(2^(expSteps q steps):ℚ)| ≤ 1 := by
    rw [abs_div,abs_of_nonneg (by positivity : (0:ℚ) ≤ 2^(expSteps q steps))]
    exact (div_le_one (by positivity)).mpr domain
  simpa [upperExp] using expUpper_sound q (expSteps q steps) 10 scale (by decide) (by decide) h

theorem upper_root_sound {q : ℚ} (q0 : 0 ≤ q) : sqrt (q:ℝ) ≤ (upperRoot q:ℝ) := by
  let z := rationalCeil (scale*scale) q
  have s : (0:ℝ)<scale := by norm_num [scale]
  have lower := rationalCeil_sound (scale:=scale*scale) (by decide) q0
  have upper : (z:ℝ) ≤ ((Nat.sqrt z+1:ℕ):ℝ)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' z).le
  apply sqrt_le_iff.mpr
  refine ⟨by unfold upperRoot; positivity,lower.trans ?_⟩
  have read : (upperRoot q:ℝ)^2 = ((Nat.sqrt z+1:ℕ):ℝ)^2/(scale*scale) := by
    unfold upperRoot z
    push_cast
    rw [div_pow]
    ring
  rw [read,Nat.cast_mul]
  exact div_le_div_of_nonneg_right upper (mul_nonneg s.le s.le)

theorem prime_error_sound {t : ℚ} (t0 : 0 < t) :
    intervalError (t:ℝ) ≤ (primeError t:ℝ) := by
  have tp : (0:ℝ)<t := Rat.cast_pos.mpr t0
  have err := upper_exp_sound (-t) 6
  rw [Rat.cast_neg] at err
  apply le_rounded
  · unfold intervalError ExplicitPrimeEstimates.reciprocalRadius integralRadius
    positivity
  · unfold intervalError
    have eq : ExplicitPrimeEstimates.reciprocalRadius (t:ℝ) = 151.3/(4*(t:ℝ)^4)+181.56/(t:ℝ)^5 := by
      unfold ExplicitPrimeEstimates.reciprocalRadius integralRadius
      field_simp
      ring
    rw [eq]
    push_cast
    exact add_le_add le_rfl err

theorem square_coefficient_sound {cut : ℚ} (positive : 0 < cut) :
    PrimeReciprocalSquareVariable.factor (cut:ℝ) ≤ (squareCoefficient cut:ℝ) := by
  have e := upper_exp_sound (-cut) 6
  rw [Rat.cast_neg] at e
  unfold PrimeReciprocalSquareVariable.factor PrimeReciprocalSquareVariable.thetaError
    squareCoefficient
  push_cast
  rw [show 3*(151.3/(cut:ℝ)^4) = 3*151.3/(cut:ℝ)^4 by ring]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left e (Rat.cast_nonneg.mpr positive.le))

@[simp] theorem cast_anchor : (anchor:ℝ)=JointPivotColumnBand1000.logAnchor := by
  norm_num [anchor,JointPivotColumnBand1000.logAnchor]

private theorem gap_eq : JointPivotPhysical1000.gap = (0.1075:ℝ) := by
  norm_num [JointPivotPhysical1000.gap, JointPivotPhysical1000.boundary,
    JointPivotUniformPhysical.gap]

@[simp] theorem cast_center (mode : Bool) : (center mode:ℝ)=JointPivotPhysical1000.center mode := by
  cases mode <;> norm_num [center,JointPivotPhysical1000.center,JointPivotPhysical1000.boundary,JointPivotUniformPhysical.center,JointPivotUniformPhysical.gap,JointPivotPhysical1077.degree]

@[simp] theorem cast_degree (mode : Bool) : (degree mode:ℝ)=JointPivotPhysical1077.degree mode := by
  cases mode <;> norm_num [degree,JointPivotPhysical1077.degree]

@[simp] theorem cast_suffix_degree (mode : Bool) : (suffixDegree mode:ℝ)=JointPivotPhysical1077.suffixDegree mode := by
  cases mode <;> norm_num [suffixDegree,JointPivotPhysical1077.suffixDegree]

@[simp] theorem short_cells_eq (mode : Bool) : shortCells mode=JointPivotSmoothRatio1000.shortLimit mode := by
  cases mode <;> rfl

@[simp] theorem cast_width (k l : ℕ) : (widthQ k l:ℝ)=JointPivotPhysical1000.frozenWidth k l := by
  unfold widthQ JointPivotPhysical1000.frozenWidth JointPivotUniformPhysical.frozenWidth JointPivotPhysical1077.roundingSlope
  push_cast
  norm_num

@[simp] theorem cast_wide (k : ℕ) : (wideWidth k:ℝ)=((k:ℝ)+1)/1000 := by simp [wideWidth]

@[simp] theorem cast_lower (mode : Bool) (k l : ℕ) :
    (bottom mode (widthQ k l):ℝ)=JointPivotColumnBand1000.lowerRate mode k l := by
  unfold bottom JointPivotColumnBand1000.lowerRate EulerScoreLaw.delta
  push_cast
  norm_num [JointPivotColumnBand1000.logAnchor]

@[simp] theorem cast_upper (mode : Bool) (k l : ℕ) :
    (top mode (widthQ k l):ℝ)=JointPivotColumnBand1000.upperRate mode k l := by
  unfold top JointPivotColumnBand1000.upperRate
  push_cast
  simp only [cast_center,cast_degree,cast_width]

@[simp] theorem cast_long (mode : Bool) (k l : ℕ) :
    (longStart mode k l:ℝ)=JointPivotColumnBand1000.floorRate mode k l := by
  unfold longStart JointPivotColumnBand1000.floorRate
  push_cast
  rw [cast_center,gap_eq]
  ring

private theorem rate_bounds {mode : Bool} {w : ℚ} (w0 : 0 ≤ w) (wBound : w ≤ 42/1000)
    (legal : (4:ℚ) ≤ bottom mode w*anchor) :
    0 < bottom mode w ∧ bottom mode w ≤ center mode ∧
    bottom mode w*anchor ≤ 64 ∧ top mode w ≤ 32*bottom mode w := by
  have apo : (0:ℚ)<anchor := by norm_num [anchor]
  have b0 := pos_of_mul_pos_left ((by norm_num : (0:ℚ)<4).trans_le legal) apo.le
  have bw : bottom mode w ≤ center mode := by
    unfold bottom
    linarith only [w0,show (0:ℚ) ≤ 0.0005/anchor by positivity]
  have bc : center mode ≤ 0.05375 := by cases mode <;> norm_num [center]
  have lp : (32:ℚ)*4/anchor ≤ 32*bottom mode w := by
    apply (div_le_iff₀ apo).mpr
    nlinarith only [legal]
  refine ⟨b0,bw,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (bw.trans bc) apo.le).trans (by norm_num [anchor])
  · refine le_trans ?_ lp
    cases mode <;> norm_num [top,center,degree,anchor] <;> linarith only [wBound]

private theorem width_bounds (k l : ℕ) : 0 ≤ widthQ k l ∧ widthQ k l ≤ wideWidth k := by
  have nn : (0:ℚ) ≤ k := Nat.cast_nonneg k
  unfold widthQ wideWidth
  refine ⟨(by norm_num : (0:ℚ) ≤ (1.000456-1)*0.55).trans (le_max_left _ _),max_le ?_ ?_⟩
  · norm_num
    linarith only [nn]
  · exact div_le_div_of_nonneg_right (sub_le_self _ (le_max_left _ _)) (by norm_num)

private theorem wide_bound {mode : Bool} {k : ℕ} (small : k < JointPivotSmoothRatio1000.shortLimit mode) :
    wideWidth k ≤ 42/1000 := by
  have k42 : k+1 ≤ 42 := (Nat.succ_le_of_lt small).trans (by cases mode <;> decide)
  unfold wideWidth
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast k42

private theorem near_legal (mode : Bool) {k : ℕ}
    (small : k < JointPivotSmoothRatio1000.shortLimit mode) (l : ℕ) :
    (4:ℚ) ≤ bottom mode (widthQ k l)*anchor := by
  apply (Rat.cast_le (K:=ℝ)).mp
  simpa only [Rat.cast_mul,Rat.cast_ofNat,cast_lower,cast_anchor] using
    JointPivotColumnBand1000.lower_rate_at_short_slot mode small l

private theorem area_legal (mode : Bool) {k : ℕ}
    (small : k < JointPivotSmoothRatio1000.shortLimit mode) :
    (4:ℚ) ≤ bottom mode (wideWidth k)*anchor := by
  have kcap : (k:ℚ)+1 ≤ (shortCells mode:ℚ) := by
    exact_mod_cast Nat.succ_le_of_lt (by rwa [short_cells_eq])
  unfold bottom wideWidth
  cases mode <;> norm_num [shortCells,center,anchor] at kcap ⊢ <;>
    linarith only [kcap]

theorem mass_quote (mode : Bool) {k : ℕ} (small : k < JointPivotSmoothRatio1000.shortLimit mode) (l : ℕ) :
    JointPivotColumnBand1000.rawMass mode k l ≤ (mass mode (widthQ k l):ℝ) := by
  let w := widthQ k l
  let lo := bottom mode w
  let hi := top mode w
  have ⟨lo0,lec,t64,_⟩ := rate_bounds (width_bounds k l).1
    ((width_bounds k l).2.trans (wide_bound small)) (near_legal mode small l)
  have ν0 : 0 ≤ degree mode := by cases mode <;> norm_num [degree]
  have edge : lo ≤ hi := lec.trans (le_add_of_nonneg_right (mul_nonneg ν0 (width_bounds k l).1))
  have ratio1 : 1 ≤ hi/lo := (le_div_iff₀ lo0).mpr (by simpa using edge)
  have logQ := upper_log_sound ratio1
  have epsQ := prime_error_sound (mul_pos lo0 (show 0 < anchor by norm_num [anchor]))
  have eq : JointPivotColumnBand1000.rawMass mode k l =
      log ((hi:ℝ)/(lo:ℝ))+intervalError ((lo:ℝ)*anchor) := by
    unfold JointPivotColumnBand1000.rawMass intervalError hi lo w
    simp only [cast_upper,cast_lower,cast_anchor,add_assoc]
  unfold mass
  rw [eq]
  apply le_rounded
  · have ln := log_nonneg (show (1:ℝ) ≤ (hi:ℝ)/(lo:ℝ) by exact_mod_cast ratio1)
    have ep : 0 ≤ intervalError ((lo:ℝ)*anchor) := by
      unfold intervalError ExplicitPrimeEstimates.reciprocalRadius integralRadius
      have pp : (0:ℝ) < lo := Rat.cast_pos.mpr lo0
      have a0 : (0:ℝ)<anchor := by norm_num [anchor]
      positivity
    exact add_nonneg ln ep
  · push_cast at logQ epsQ ⊢
    exact add_le_add logQ epsQ

private theorem pair_quote {n : ℕ} (height : 1000 ≤ height2 n) (mode : Bool)
    {w : ℚ} (w0 : 0 ≤ w) (wMax : w ≤ 42/1000) (legal : (4:ℚ) ≤ bottom mode w*anchor) :
    JointPivotPrimeMass.sharpTriangle (JointPivotPhysical1077.degree mode)
      (JointPivotPhysical1000.center mode*logReference n)
      ((JointPivotPhysical1000.center mode-(w:ℝ)-EulerScoreLaw.delta/(1000*log 2))*logReference n) ≤
        (pair mode w:ℝ) := by
  let L := logReference n
  let lo := bottom mode w
  let a := center mode
  let ν := degree mode
  let raw := JointPivotPhysical1000.center mode-(w:ℝ)-EulerScoreLaw.delta/(1000*log 2)
  let A := upperLog (a/lo)
  let B := upperLog (((ν+1)*a-ν*lo)/lo)
  let E := primeError (lo*anchor)
  have ⟨loP,loA,_,_⟩ := rate_bounds w0 wMax legal
  have loR : (0:ℝ)<lo := Rat.cast_pos.mpr loP
  have aL : (lo:ℝ) ≤ a := Rat.cast_le.mpr loA
  have ν0 : 0 ≤ ν := by cases h : mode <;> norm_num [ν,degree,h]
  have νR : (0:ℝ) ≤ ν := Rat.cast_nonneg.mpr ν0
  have Llo : (anchor:ℝ) ≤ L := by
    rw [cast_anchor]
    exact JointPivotColumnBand1000.height_floor height
  have Lp : 0 < L := (by norm_num [anchor] : 0 < (anchor:ℝ)).trans_le Llo
  have t : 0 < (lo:ℝ)*anchor := mul_pos loR (by norm_num [anchor])
  have e0 : 0 ≤ EulerScoreLaw.delta := by norm_num [EulerScoreLaw.delta]
  have err : EulerScoreLaw.delta/(1000*log 2) ≤ EulerScoreLaw.delta/(1000*0.6931471803) :=
    div_le_div_of_nonneg_left e0 (by norm_num)
      (mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (by norm_num))
  have loOrder : (lo:ℝ) ≤ raw := by
    unfold raw lo bottom
    push_cast
    simp only [cast_center,cast_anchor,JointPivotColumnBand1000.logAnchor]
    norm_num [EulerScoreLaw.delta] at err ⊢
    linarith only [err]
  have ra : raw ≤ (a:ℝ) := by
    have ww : (0:ℝ) ≤ w := Rat.cast_nonneg.mpr w0
    have p : 0 ≤ EulerScoreLaw.delta/(1000*log 2) := by positivity
    change JointPivotPhysical1000.center mode-(w:ℝ)-EulerScoreLaw.delta/(1000*log 2) ≤ (center mode:ℝ)
    rw [cast_center]
    linarith only [ww,p]
  have A1 : 1 ≤ a/lo := (le_div_iff₀ loP).mpr (by simpa using loA)
  have B1 : 1 ≤ ((ν+1)*a-ν*lo)/lo := by
    apply (le_div_iff₀ loP).mpr
    nlinarith only [loA,mul_nonneg ν0 (sub_nonneg.mpr loA)]
  have boundA : log ((a:ℝ)/(lo:ℝ)) ≤ (A:ℝ) := by
    have x := upper_log_sound A1
    push_cast at x
    exact x
  have boundB : log (innerTop (ν:ℝ) (a:ℝ) (lo:ℝ)/(lo:ℝ)) ≤ (B:ℝ) := by
    have x := upper_log_sound B1
    push_cast at x
    exact x
  have expQ := prime_error_sound (mul_pos loP (show 0 < anchor by norm_num [anchor]))
  have eCap : intervalError ((lo:ℝ)*L) ≤ (E:ℝ) := by
    refine (intervalError_antitone t (mul_le_mul_of_nonneg_left Llo loR.le)).trans ?_
    push_cast at expQ
    exact expQ
  have loSharp := JointPivotPrimeMass.sharp_triangle_of_quotes νR loR aL Lp eCap boundA boundB
  have enlarged := JointPivotPrimeMass.sharp_triangle_antitone_lower νR
    (mul_pos loR Lp) (mul_le_mul_of_nonneg_right loOrder Lp.le) (mul_le_mul_of_nonneg_right ra Lp.le)
  have bound : JointPivotPrimeMass.sharpTriangle (JointPivotPhysical1077.degree mode)
      (JointPivotPhysical1000.center mode*logReference n) (raw*L) ≤
        ((ν:ℝ)+1)/2*(A:ℝ)^2+((B:ℝ)+(A:ℝ)+(E:ℝ))*(E:ℝ) := by
    simpa only [ν,a,L,cast_degree,cast_center] using enlarged.trans loSharp
  refine bound.trans ?_
  have A0 : 0 ≤ (A:ℝ) := (log_nonneg (by exact_mod_cast A1)).trans (upper_log_sound A1)
  have B0 : 0 ≤ (B:ℝ) := (log_nonneg (by exact_mod_cast B1)).trans (upper_log_sound B1)
  have E0 : 0 ≤ (E:ℝ) := Rat.cast_nonneg.mpr (rounded_nonneg _)
  unfold pair
  exact le_rounded (by positivity) (by push_cast; exact le_rfl)

private theorem independent_ratio_eq (mode : Bool) (k : ℕ) (w : ℚ) :
    (independentRatio mode k w:ℝ) = JointPivotSmoothRatio1000.quotientRate mode k/
      ((JointPivotPhysical1000.gap-JointPivotPhysical1000.center mode+(w:ℝ))/JointPivotPhysical1077.suffixDegree mode) := by
  unfold independentRatio quotientRate JointPivotSmoothRatio1000.quotientRate
  push_cast
  simp only [cast_center,cast_degree,cast_wide,cast_suffix_degree,div_div_eq_mul_div]
  rw [mul_comm (JointPivotPhysical1077.suffixDegree mode),gap_eq]

private theorem joint_ratio_eq (mode : Bool) (k l : ℕ) :
    (jointRatio mode k l:ℝ) = JointPivotSmoothRatio1000.quotientRate mode k/
      JointPivotSmoothRatio1000.jointRate mode k l := by
  unfold jointRatio quotientRate JointPivotSmoothRatio1000.jointRate JointPivotSmoothRatio1000.quotientRate
  push_cast
  simp only [cast_center,cast_degree,cast_wide,cast_suffix_degree,div_div_eq_mul_div]
  rw [mul_comm (JointPivotPhysical1077.suffixDegree mode)]

private theorem quotient_rate_eq (mode : Bool) (k : ℕ) :
    (quotientRate mode k:ℝ) = JointPivotSmoothRatio1000.quotientRate mode k := by
  unfold quotientRate JointPivotSmoothRatio1000.quotientRate
  push_cast
  simp only [cast_degree,cast_center,cast_wide]

theorem near_profile_eq (mode : Bool) (k l : ℕ) :
    nearProfileSlot mode k l = JointPivotSmoothRatio1000.meshSlot mode k l := by
  unfold nearProfileSlot JointPivotSmoothRatio1000.meshSlot JointPivotSmoothRatio1000.smoothRatio
  rw [←Int.floor_toNat,←Int.floor_toNat,←Rat.floor_cast (α:=ℝ)]
  push_cast
  rw [independent_ratio_eq,joint_ratio_eq,quotient_rate_eq,cast_width]
  rfl

theorem area_profile_eq (mode : Bool) (k : ℕ) :
    areaProfileSlot mode k = JointPivotAreaTail1000.areaSlot mode k := by
  unfold areaProfileSlot JointPivotAreaTail1000.areaSlot JointPivotAreaTail1000.areaRatio
  rw [←Int.floor_toNat,←Int.floor_toNat,←Rat.floor_cast (α:=ℝ)]
  push_cast
  rw [independent_ratio_eq,quotient_rate_eq,cast_wide]
  rfl

theorem near_quote {n : ℕ} (height : 1000 ≤ height2 n) (mode : Bool)
    {k : ℕ} (small : k < JointPivotSmoothRatio1000.shortLimit mode) (l : ℕ) :
    JointPivotLowRows1000.nearDensity n mode k l ≤
      (pair mode (widthQ k l)*PivotMesh321000.profile (nearProfileSlot mode k l):ℚ) := by
  unfold JointPivotLowRows1000.nearDensity JointPivotRowDensity1000.logLower
  push_cast
  rw [near_profile_eq]
  have cap := pair_quote height mode (width_bounds k l).1
    ((width_bounds k l).2.trans (wide_bound small)) (near_legal mode small l)
  rw [cast_width] at cap
  calc
    _ ≤ (PivotMesh321000.profile (JointPivotSmoothRatio1000.meshSlot mode k l):ℝ)*
        (pair mode (widthQ k l):ℝ) := mul_le_mul_of_nonneg_left cap (PivotMesh321000.profile_nonneg _)
    _ = _ := mul_comm _ _

theorem area_quote_raw {n : ℕ} (height : 1000 ≤ height2 n) (mode : Bool)
    {k : ℕ} (small : k < JointPivotSmoothRatio1000.shortLimit mode) :
    JointPivotLowRows1000.areaDensity n mode k ≤
      (pair mode (wideWidth k)*PivotMesh321000.profile (areaProfileSlot mode k):ℚ) := by
  unfold JointPivotLowRows1000.areaDensity JointPivotAreaTail1000.looseLogLower
  push_cast
  rw [area_profile_eq]
  have cap := pair_quote height mode (by unfold wideWidth; positivity : 0 ≤ wideWidth k)
    (wide_bound small) (area_legal mode small)
  rw [cast_wide] at cap
  calc
    _ ≤ (PivotMesh321000.profile (JointPivotAreaTail1000.areaSlot mode k):ℝ)*
        (pair mode (wideWidth k):ℝ) := mul_le_mul_of_nonneg_left cap (PivotMesh321000.profile_nonneg _)
    _ = _ := mul_comm _ _

#print axioms upper_exp_sound
#print axioms upper_root_sound
#print axioms mass_quote
#print axioms near_quote
#print axioms area_quote_raw

end
end OppermannP2.JointPivotNumeric1000
