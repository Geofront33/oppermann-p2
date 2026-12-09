import JointPivotHarmonicNumeric988
import JointPivotHarmonicColumn

/-! Transfer the rational endpoint quotes to the physical loss cells. -/

namespace OppermannP2.JointPivotHarmonicNumeric988

open Finset Real
open LegendreP2.DyadicPrimeMass (Theta4)
open TentTailCount (logReference)
open TailHeight (height2)
open OppermannP2.ScoreSieveDirectedTranscendentals (rationalCeil rationalCeil_sound expUpper_sound log_bounds)
open JointPivotPrimeMass (innerTop intervalError intervalError_antitone)
open private integralRadius from OppermannP2.Analytic.ExplicitPrimeEstimates
open JointPivotNumeric1000 (scale rounded upperLog upperExp upperRoot primeError squareCoefficient
  le_rounded upper_log_sound upper_exp_sound upper_root_sound prime_error_sound square_coefficient_sound rounded_nonneg)
open scoped Classical

noncomputable section

@[simp] theorem cast_anchor : (anchor:ℝ)=JointPivotHarmonicColumn.logAnchor 988 := by
  norm_num [anchor,JointPivotHarmonicColumn.logAnchor]

private theorem gap_eq : JointPivotUniformPhysical.gap 0.442 = (0.108:ℝ) := by
  norm_num [JointPivotUniformPhysical.gap]

@[simp] theorem cast_center (mode : Bool) : (center mode:ℝ)=JointPivotUniformPhysical.center 0.442 mode := by
  cases mode <;> norm_num [center,JointPivotUniformPhysical.center,JointPivotUniformPhysical.gap,JointPivotPhysical1077.degree]

@[simp] theorem cast_degree (mode : Bool) : (degree mode:ℝ)=JointPivotPhysical1077.degree mode := by
  cases mode <;> norm_num [degree,JointPivotPhysical1077.degree]

@[simp] theorem cast_suffix_degree (mode : Bool) : (suffixDegree mode:ℝ)=JointPivotPhysical1077.suffixDegree mode := by
  cases mode <;> norm_num [suffixDegree,JointPivotPhysical1077.suffixDegree]

@[simp] theorem short_cells_eq (mode : Bool) : shortCells mode=JointPivotHarmonicMasks.shortLimit 0.442 988 mode := by
  unfold JointPivotHarmonicMasks.shortLimit
  have floor_eq {a : ℝ} {k : ℕ} (lo : (k : ℝ) ≤ a) (hi : a < (k : ℝ)+1) : k = ⌊a⌋₊ := by
    have ae := (Nat.cast_nonneg k).trans lo
    have t := (Nat.floor_le ae).trans_lt hi
    exact le_antisymm (Nat.le_floor lo) (Nat.lt_succ_iff.mp (by exact_mod_cast t))
  cases mode <;> apply floor_eq <;>
    norm_num [shortCells,JointPivotUniformPhysical.center,JointPivotUniformPhysical.gap,JointPivotPhysical1077.degree]

@[simp] theorem cast_width (k l : ℕ) : (widthQ k l:ℝ)=JointPivotUniformPhysical.frozenWidth 988 k l := by
  unfold widthQ JointPivotUniformPhysical.frozenWidth JointPivotPhysical1077.roundingSlope
  push_cast
  norm_num

@[simp] theorem cast_wide (k : ℕ) : (wideWidth k:ℝ)=((k:ℝ)+1)/988 := by simp [wideWidth]

@[simp] theorem cast_lower (mode : Bool) (k l : ℕ) :
    (bottom mode (widthQ k l):ℝ)=JointPivotHarmonicColumn.lowerRate 0.442 988 mode k l := by
  unfold bottom JointPivotHarmonicColumn.lowerRate EulerScoreLaw.delta
  push_cast
  rw [cast_center,cast_width]
  norm_num [JointPivotHarmonicColumn.logAnchor]

@[simp] theorem cast_upper (mode : Bool) (k l : ℕ) :
    (top mode (widthQ k l):ℝ)=JointPivotHarmonicColumn.upperRate 0.442 988 mode k l := by
  unfold top JointPivotHarmonicColumn.upperRate
  push_cast
  simp only [cast_center,cast_degree,cast_width]

@[simp] theorem cast_long (mode : Bool) (k l : ℕ) :
    (longStart mode k l:ℝ)=JointPivotHarmonicColumn.floorRate 0.442 988 mode k l := by
  unfold longStart JointPivotHarmonicColumn.floorRate
  push_cast
  rw [cast_center,gap_eq]
  ring

private theorem rate_bounds {mode : Bool} {w : ℚ} (w0 : 0 ≤ w) (wBound : w ≤ 45/988)
    (legal : (4:ℚ) ≤ bottom mode w*anchor) :
    0 < bottom mode w ∧ bottom mode w ≤ center mode ∧
    bottom mode w*anchor ≤ 64 ∧ top mode w ≤ 32*bottom mode w := by
  have apo : (0:ℚ)<anchor := by norm_num [anchor]
  have b0 := pos_of_mul_pos_left ((by norm_num : (0:ℚ)<4).trans_le legal) apo.le
  have bw : bottom mode w ≤ center mode := by
    unfold bottom
    linarith only [w0,show (0:ℚ) ≤ 0.0005/anchor by positivity]
  have bc : center mode ≤ 0.054 := by cases mode <;> norm_num [center]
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

private theorem wide_bound {mode : Bool} {k : ℕ} (small : k < JointPivotHarmonicMasks.shortLimit 0.442 988 mode) :
    wideWidth k ≤ 45/988 := by
  have k45 : k+1 ≤ 45 := (Nat.succ_le_of_lt small).trans (by
    rw [←short_cells_eq]
    cases mode <;> decide)
  unfold wideWidth
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast k45

private theorem area_legal (mode : Bool) {k : ℕ}
    (small : k < JointPivotHarmonicMasks.shortLimit 0.442 988 mode) :
    (4:ℚ) ≤ bottom mode (wideWidth k)*anchor := by
  have kcap : (k:ℚ)+1 ≤ (shortCells mode:ℚ) := by
    exact_mod_cast Nat.succ_le_of_lt (by rwa [short_cells_eq])
  unfold bottom wideWidth
  cases mode <;> norm_num [shortCells,center,anchor] at kcap ⊢ <;>
    linarith only [kcap]

private theorem near_legal (mode : Bool) {k : ℕ}
    (small : k < JointPivotHarmonicMasks.shortLimit 0.442 988 mode) (l : ℕ) :
    (4 : ℚ) ≤ bottom mode (widthQ k l)*anchor := by
  have w := (width_bounds k l).2
  have a := area_legal mode small
  refine a.trans (mul_le_mul_of_nonneg_right ?_ (by norm_num [anchor]))
  unfold bottom
  linarith only [w]

theorem near_log_legal (mode : Bool) {k : ℕ}
    (small : k < JointPivotHarmonicMasks.shortLimit 0.442 988 mode) (l : ℕ) :
    (4 : ℝ) ≤ JointPivotHarmonicColumn.lowerRate 0.442 988 mode k l*JointPivotHarmonicColumn.logAnchor 988 := by
  simpa only [Rat.cast_mul,Rat.cast_ofNat,cast_lower,cast_anchor] using
    (Rat.cast_le (K := ℝ)).mpr (near_legal mode small l)

theorem mass_quote (mode : Bool) {k : ℕ} (small : k < JointPivotHarmonicMasks.shortLimit 0.442 988 mode) (l : ℕ) :
    JointPivotHarmonicColumn.rawMass 0.442 988 mode k l ≤ (mass mode (widthQ k l):ℝ) := by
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
  have eq : JointPivotHarmonicColumn.rawMass 0.442 988 mode k l =
      log ((hi:ℝ)/(lo:ℝ))+intervalError ((lo:ℝ)*anchor) := by
    unfold JointPivotHarmonicColumn.rawMass intervalError hi lo w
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

private theorem pair_quote {n : ℕ} (height : 988 ≤ height2 n) (mode : Bool)
    {w : ℚ} (w0 : 0 ≤ w) (wMax : w ≤ 45/988) (legal : (4:ℚ) ≤ bottom mode w*anchor) :
    JointPivotPrimeMass.sharpTriangle (JointPivotPhysical1077.degree mode)
      (JointPivotUniformPhysical.center 0.442 mode*logReference n)
      ((JointPivotUniformPhysical.center 0.442 mode-(w:ℝ)-EulerScoreLaw.delta/(988*log 2))*logReference n) ≤
        (pair mode w:ℝ) := by
  let L := logReference n
  let lo := bottom mode w
  let a := center mode
  let ν := degree mode
  let raw := JointPivotUniformPhysical.center 0.442 mode-(w:ℝ)-EulerScoreLaw.delta/(988*log 2)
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
    exact JointPivotHarmonicColumn.height_floor (by norm_num) height
  have Lp : 0 < L := (by norm_num [anchor] : 0 < (anchor:ℝ)).trans_le Llo
  have t : 0 < (lo:ℝ)*anchor := mul_pos loR (by norm_num [anchor])
  have e0 : 0 ≤ EulerScoreLaw.delta := by norm_num [EulerScoreLaw.delta]
  have err : EulerScoreLaw.delta/(988*log 2) ≤ EulerScoreLaw.delta/(988*0.6931471803) :=
    div_le_div_of_nonneg_left e0 (by norm_num)
      (mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (by norm_num))
  have loOrder : (lo:ℝ) ≤ raw := by
    unfold raw lo bottom
    push_cast
    simp only [cast_center,cast_anchor,JointPivotHarmonicColumn.logAnchor]
    norm_num [EulerScoreLaw.delta] at err ⊢
    linarith only [err]
  have ra : raw ≤ (a:ℝ) := by
    have ww : (0:ℝ) ≤ w := Rat.cast_nonneg.mpr w0
    have p : 0 ≤ EulerScoreLaw.delta/(988*log 2) := by positivity
    change JointPivotUniformPhysical.center 0.442 mode-(w:ℝ)-EulerScoreLaw.delta/(988*log 2) ≤ (center mode:ℝ)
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
      (JointPivotUniformPhysical.center 0.442 mode*logReference n) (raw*L) ≤
        ((ν:ℝ)+1)/2*(A:ℝ)^2+((B:ℝ)+(A:ℝ)+(E:ℝ))*(E:ℝ) := by
    simpa only [ν,a,L,cast_degree,cast_center] using enlarged.trans loSharp
  refine bound.trans ?_
  have A0 : 0 ≤ (A:ℝ) := (log_nonneg (by exact_mod_cast A1)).trans (upper_log_sound A1)
  have B0 : 0 ≤ (B:ℝ) := (log_nonneg (by exact_mod_cast B1)).trans (upper_log_sound B1)
  have E0 : 0 ≤ (E:ℝ) := Rat.cast_nonneg.mpr (rounded_nonneg _)
  unfold pair
  exact le_rounded (by positivity) (by push_cast; exact le_rfl)

theorem near_profile_eq (mode : Bool) (k l : ℕ) :
    nearProfileSlot mode k l = JointPivotHarmonicRatio.slot 0.442 988 mode k l := by
  unfold nearProfileSlot JointPivotHarmonicRatio.slot JointPivotHarmonicRatio.meshRatio
  rw [←Int.floor_toNat,←Int.floor_toNat,←Rat.floor_cast (α := ℝ)]
  unfold independentRate jointRate quotientRate JointPivotHarmonicRatio.quotientRate
    JointPivotHarmonicRatio.independentRate JointPivotHarmonicRatio.jointRate
  push_cast
  simp only [cast_degree,cast_center,cast_width,cast_wide,cast_suffix_degree,gap_eq]
  norm_num [JointPivotHarmonicRatio.rate,JointPivotHarmonicRatio.quotientRate]

theorem area_profile_eq (mode : Bool) (k : ℕ) :
    areaProfileSlot mode k = JointPivotHarmonicRatio.looseSlot 0.442 988 mode k := by
  unfold areaProfileSlot JointPivotHarmonicRatio.looseSlot JointPivotHarmonicRatio.looseCap
  rw [←Int.floor_toNat,←Int.floor_toNat,←Rat.floor_cast (α := ℝ)]
  unfold independentRate quotientRate JointPivotHarmonicRatio.quotientRate
  push_cast
  simp only [cast_degree,cast_center,cast_wide,cast_suffix_degree,gap_eq]

theorem near_quote {n : ℕ} (height : 988 ≤ height2 n) (mode : Bool)
    {k : ℕ} (small : k < JointPivotHarmonicMasks.shortLimit 0.442 988 mode) (l : ℕ) :
    JointPivotHarmonicMasks.nearDensity 0.442 988 n mode k l ≤
      (pair mode (widthQ k l)*PivotHarmonicMesh32.profile (nearProfileSlot mode k l):ℚ) := by
  unfold JointPivotHarmonicMasks.nearDensity JointPivotHarmonicRows.logLowerAt
  push_cast
  rw [near_profile_eq]
  have cap := pair_quote height mode (width_bounds k l).1
    ((width_bounds k l).2.trans (wide_bound small)) (near_legal mode small l)
  rw [cast_width] at cap
  calc
    _ ≤ (PivotHarmonicMesh32.profile (JointPivotHarmonicRatio.slot 0.442 988 mode k l):ℝ)*
        (pair mode (widthQ k l):ℝ) := mul_le_mul_of_nonneg_left cap (PivotHarmonicMesh32.profile_nonneg _)
    _ = _ := mul_comm _ _

theorem area_quote_raw {n : ℕ} (height : 988 ≤ height2 n) (mode : Bool)
    {k : ℕ} (small : k < JointPivotHarmonicMasks.shortLimit 0.442 988 mode) :
    JointPivotHarmonicMasks.areaDensity 0.442 988 n mode k ≤
      (pair mode (wideWidth k)*PivotHarmonicMesh32.profile (areaProfileSlot mode k):ℚ) := by
  unfold JointPivotHarmonicMasks.areaDensity JointPivotHarmonicRatio.looseLower
  push_cast
  rw [area_profile_eq]
  have cap := pair_quote height mode (by unfold wideWidth; positivity : 0 ≤ wideWidth k)
    (wide_bound small) (area_legal mode small)
  rw [cast_wide] at cap
  calc
    _ ≤ (PivotHarmonicMesh32.profile (JointPivotHarmonicRatio.looseSlot 0.442 988 mode k):ℝ)*
        (pair mode (wideWidth k):ℝ) := mul_le_mul_of_nonneg_left cap (PivotHarmonicMesh32.profile_nonneg _)
    _ = _ := mul_comm _ _

private theorem cast_ceil (x : ℚ) : ⌈(x:ℝ)⌉₊ = ⌈x⌉₊ := by
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    exact_mod_cast (Nat.le_ceil x)
  · apply Nat.ceil_le.mpr
    exact_mod_cast (Nat.le_ceil (x:ℝ))

private theorem read_rank (mode : Bool) (k l : ℕ) :
    firstOrdinaryRank mode (top mode (widthQ k l)) (longStart mode k l) =
      JointPivotHarmonicColumn.ordinaryRank 0.442 988 mode k l := by
  unfold firstOrdinaryRank JointPivotHarmonicColumn.ordinaryRank
  have read : ⌈longStart mode k l/top mode (widthQ k l)⌉₊ =
      ⌈JointPivotHarmonicColumn.floorRate 0.442 988 mode k l/JointPivotHarmonicColumn.upperRate 0.442 988 mode k l⌉₊ := by
    rw [←cast_ceil]
    push_cast
    rw [cast_long,cast_upper]
  have parity (a : ℕ) : (decide (a%2=0) = mode) ↔ (a%2=0 ↔ mode=true) := by
    cases mode <;> by_cases he : a%2=0 <;> simp [he]
  simp only [read,parity]

private theorem plain_bound (mode : Bool) (k l : ℕ) {W : ℚ} (W0 : 0 ≤ W)
    (expBound : exp (W:ℝ) ≤ (upperExp W 3:ℝ))
    (cutp : (0:ℝ) < JointPivotHarmonicColumn.lowerRate 0.442 988 mode k l*JointPivotHarmonicColumn.logAnchor 988) :
    JointPivotHarmonicColumn.ordinaryMoment 0.442 988 mode k l (W:ℝ) ≤
      (ordinary mode W (bottom mode (widthQ k l)) (top mode (widthQ k l)) (longStart mode k l):ℝ) := by
  let r := JointPivotHarmonicColumn.ordinaryRank 0.442 988 mode k l
  let cut := JointPivotHarmonicColumn.lowerRate 0.442 988 mode k l*JointPivotHarmonicColumn.logAnchor 988
  have wr : 0 ≤ (W:ℝ) := Rat.cast_nonneg.mpr W0
  let t := bottom mode (widthQ k l)*anchor
  have same : (t:ℝ)=cut := by unfold t cut; rw [Rat.cast_mul,cast_lower,cast_anchor]
  have tp : 0 < t := Rat.cast_pos.mp (by rw [same]; exact cutp)
  have q := square_coefficient_sound tp
  have scaled : PrimeReciprocalSquareVariable.factor cut/cut ≤
      (squareCoefficient t:ℝ)/cut := by
    rw [same] at q
    exact div_le_div_of_nonneg_right q cutp.le
  have min0 : 0 ≤ min (W:ℝ) (PrimeReciprocalSquareVariable.factor cut/cut) :=
    le_min wr (div_nonneg (PrimeReciprocalSquareVariable.factor_nonneg cutp.le) cutp.le)
  unfold ordinary JointPivotHarmonicColumn.ordinaryMoment
  rw [read_rank]
  push_cast
  rw [cast_lower,cast_anchor]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul expBound (min_le_min le_rfl scaled) min0
      (Rat.cast_nonneg.mpr (by unfold upperExp; positivity))) (pow_nonneg wr _)) (by positivity)

private theorem marked_bound (mode : Bool) (k l : ℕ) {W : ℚ} (W0 : 0 ≤ W)
    (expBound : exp (W:ℝ) ≤ (upperExp W 3:ℝ)) :
    JointPivotHarmonicColumn.markedMoment 0.442 988 mode k l (W:ℝ) ≤
      ((2.004*marked mode W (top mode (widthQ k l)) (longStart mode k l)/anchor:ℚ):ℝ) := by
  let r := JointPivotHarmonicColumn.firstMarkedRank mode
  let markFloor := JointPivotHarmonicColumn.markRate 0.442 988 mode k l
  let edge : ℝ := 31/250
  let L := JointPivotHarmonicColumn.logAnchor 988
  have wr : 0 ≤ (W:ℝ) := Rat.cast_nonneg.mpr W0
  have rp : 0 < markFloor := (by norm_num : (0:ℝ)<31/250).trans_le (le_max_left _ _)
  have lp : 0 < L := by norm_num [L,JointPivotHarmonicColumn.logAnchor]
  have rEq : firstMarkedRank mode = r := by cases mode <;> rfl
  have mr : max (0.124:ℝ) ((longStart mode k l:ℝ)-(r:ℝ)*(top mode (widthQ k l):ℝ)) = markFloor := by
    unfold markFloor JointPivotHarmonicColumn.markRate
    simp only [cast_long,cast_upper]
    norm_num [r]
  unfold marked JointPivotHarmonicColumn.markedMoment
  rw [rEq]
  push_cast
  have normalize :
      (2.004:ℝ)*((W:ℝ)^r/(r.factorial:ℝ)*(1-2.104*markFloor)^2/markFloor+
        (upperExp W 3:ℝ)*(W:ℝ)^(r+2)/((r+2).factorial:ℝ)*(1-2.104*edge)^2/edge)/L =
      JointPivotHarmonicColumn.markCost 988 markFloor*((W:ℝ)^r/(r.factorial:ℝ))+
        JointPivotHarmonicColumn.markCost 988 edge*((W:ℝ)^(r+2)/((r+2).factorial:ℝ)*(upperExp W 3:ℝ)) := by
    simp only [JointPivotHarmonicColumn.markCost,L,div_eq_mul_inv,mul_inv]
    norm_num
    ring
  have diff :
      JointPivotHarmonicColumn.markCost 988 markFloor*((W:ℝ)^r/(r.factorial:ℝ))+
        JointPivotHarmonicColumn.markCost 988 edge*((W:ℝ)^(r+2)/((r+2).factorial:ℝ)*exp (W:ℝ)) ≤
      JointPivotHarmonicColumn.markCost 988 markFloor*((W:ℝ)^r/(r.factorial:ℝ))+
        JointPivotHarmonicColumn.markCost 988 edge*((W:ℝ)^(r+2)/((r+2).factorial:ℝ)*(upperExp W 3:ℝ)) := by
    have e0 : 0 ≤ JointPivotHarmonicColumn.markCost 988 edge := by
      unfold JointPivotHarmonicColumn.markCost JointPivotHarmonicColumn.logAnchor edge
      positivity
    have ratio0 : 0 ≤ (W:ℝ)^(r+2)/((r+2).factorial:ℝ) := by positivity
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left expBound ratio0) e0)
  refine diff.trans_eq ?_
  rw [←normalize]
  unfold taper
  push_cast
  rw [mr]
  norm_num [edge,L,JointPivotHarmonicColumn.markCost]

/-- Quote the norm using only the band moments at the representative.
The comparison fee and the short-axis density are applied afterwards. -/
theorem norm_quote_from_exp (mode : Bool) (k l : ℕ)
    (small : k < JointPivotHarmonicMasks.shortLimit 0.442 988 mode) (W : ℚ) (W0 : 0 ≤ W)
    (expBound : exp (W:ℝ) ≤ (upperExp W 3:ℝ)) :
    min 1 ((0.896*sqrt (4*JointPivotHarmonicColumn.ordinaryMoment 0.442 988 mode k l (W:ℝ))+
      sqrt (JointPivotHarmonicColumn.markedMoment 0.442 988 mode k l (W:ℝ)))/1.644) ≤
    (norm mode W (bottom mode (widthQ k l)) (top mode (widthQ k l)) (longStart mode k l):ℝ) := by
  have cutp := (by norm_num : (0:ℝ)<4).trans_le
    (near_log_legal mode small l)
  have ordinaryBound := plain_bound mode k l W0 expBound cutp
  have markedBound := marked_bound mode k l W0 expBound
  have w0 : 0 ≤ (W:ℝ) := Rat.cast_nonneg.mpr W0
  have ord0 : 0 ≤ JointPivotHarmonicColumn.ordinaryMoment 0.442 988 mode k l (W:ℝ) := by
    unfold JointPivotHarmonicColumn.ordinaryMoment
    let cut := JointPivotHarmonicColumn.lowerRate 0.442 988 mode k l*JointPivotHarmonicColumn.logAnchor 988
    have floor0 : 0 ≤ min (W:ℝ) (PrimeReciprocalSquareVariable.factor cut/cut) :=
      le_min w0 (div_nonneg (PrimeReciprocalSquareVariable.factor_nonneg cutp.le) cutp.le)
    dsimp only
    positivity
  have mk0 : 0 ≤ JointPivotHarmonicColumn.markedMoment 0.442 988 mode k l (W:ℝ) := by
    unfold JointPivotHarmonicColumn.markedMoment JointPivotHarmonicColumn.markCost
    have mark0 : 0 < JointPivotHarmonicColumn.markRate 0.442 988 mode k l :=
      (by norm_num : (0:ℝ)<31/250).trans_le (le_max_left _ _)
    have h0 : 0 < JointPivotHarmonicColumn.logAnchor 988 := by norm_num [JointPivotHarmonicColumn.logAnchor]
    positivity
  have org0 : 0 ≤ 4*ordinary mode W (bottom mode (widthQ k l)) (top mode (widthQ k l)) (longStart mode k l) := by
    have cast0 : 0 ≤ ((4*ordinary mode W (bottom mode (widthQ k l)) (top mode (widthQ k l))
        (longStart mode k l):ℚ):ℝ) := by
      push_cast
      exact mul_nonneg (by norm_num) (ord0.trans ordinaryBound)
    exact Rat.cast_nonneg.mp cast0
  have orgRoot := upper_root_sound org0
  have markRoot := upper_root_sound (Rat.cast_nonneg.mp (mk0.trans markedBound))
  push_cast at orgRoot
  unfold norm
  push_cast
  apply min_le_min_left
  apply le_rounded (by positivity)
  push_cast
  exact div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left ((sqrt_le_sqrt (mul_le_mul_of_nonneg_left ordinaryBound
      (by norm_num))).trans orgRoot) (by norm_num)) ((sqrt_le_sqrt markedBound).trans markRoot)) (by norm_num)

theorem norm_quote (mode : Bool) (k l : ℕ)
    (small : k < JointPivotHarmonicMasks.shortLimit 0.442 988 mode) :
    let w := widthQ k l
    let W := mass mode w
    min 1 ((0.896*sqrt (4*JointPivotHarmonicColumn.ordinaryMoment 0.442 988 mode k l (W:ℝ))+
      sqrt (JointPivotHarmonicColumn.markedMoment 0.442 988 mode k l (W:ℝ)))/1.644) ≤
    (norm mode W (bottom mode w) (top mode w) (longStart mode k l):ℝ) := by
  intro w W
  have W0 : 0 ≤ W := rounded_nonneg _
  exact norm_quote_from_exp mode k l small W W0 (upper_exp_sound W 3)


#print axioms mass_quote
#print axioms near_quote
#print axioms area_quote_raw

end
end OppermannP2.JointPivotHarmonicNumeric988
