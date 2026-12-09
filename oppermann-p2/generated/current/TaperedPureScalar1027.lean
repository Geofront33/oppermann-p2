import TaperedPureCubic1027
import PureMarkEndpointPrices
import FeeWeightedInverse

/-! Freeze the tapered pure diagonal in one scalar quote on h ≥ 1027. -/

namespace OppermannP2.TaperedPureScalar1027

open Real PureMarkEndpointPrices
open PureMarkRay1230 (eta)
open PrefixCrossedMomentsAudit (dyad)
open TaperedPureCubic1027 (c0 linear quadratic)
open PureMarkCubicMoment (q g0 g1 g2 g3 r0 r1 r2)
open private dyad_pos dyad_add from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private dyad_bound integer_dyad_bound inverse_rpow_bound from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit

noncomputable section

def pivot (h : ℝ) : ℝ := (Y+1/2-28/29)*h/3-0.72
def slope : ℝ := Y/2-1/4-(Y+1/2-28/29)/6
def body (a : ℝ) : ℝ := c0 a+(16/15)*a*2.27*1.547

def diagonalBudget (h : ℝ) : ℝ :=
  (6.27/4)*sqrt (1/2:ℝ)*(0.4949:ℝ)^(-(1/2):ℝ)*eta 0.4 (h*log 2)/(Y*h)*
    body (pivot h)*dyad ((Y/2-1/4)*h-pivot h/2)

theorem pivot_lower {h : ℝ} (height : 1027 ≤ h) : 2.6 ≤ pivot h := by
  unfold pivot Y
  linarith only [height]

private theorem body_scale_from {anchor h : ℝ} (pos : 0 < anchor) (height : anchor ≤ h)
    (age : 0.72 ≤ pivot anchor) :
    body (pivot h) ≤ body (pivot anchor)*(h/anchor)^2 := by
  let y := h/anchor
  have y1 : 1 ≤ y := (one_le_div pos).mpr height
  have y0 : 0 ≤ y := zero_le_one.trans y1
  have y2 : 1 ≤ y^2 := by nlinarith only [y1,sq_nonneg (y-1)]
  have grow : pivot h ≤ pivot anchor*y^2 := by
    have heq : h=anchor*y := by unfold y; field_simp [pos.ne']
    have line : pivot h=pivot anchor*y+0.72*(y-1) := by
      rw [heq]
      unfold pivot
      ring
    rw [line]
    have pad := mul_le_mul_of_nonneg_right age (sub_nonneg.mpr y1)
    have left : 0 ≤ pivot anchor := (by norm_num : (0:ℝ)≤0.72).trans age
    nlinarith only [pad,mul_nonneg left (sq_nonneg (y-1))]
  let B := body 1-body 0
  have linearBody (a : ℝ) : body a = body 0+B*a := by
    unfold B body c0
    ring
  have B0 : 0 ≤ B := by
    norm_num [B,body,c0,linear,quadratic,r0,r1,r2,g0,g1,g2,g3,q]
  have const0 : 0 ≤ body 0 := by
    norm_num [body,c0,linear,quadratic,r0,r1,r2,g0,g1,g2,g3,q]
  rw [linearBody (pivot h),linearBody (pivot anchor)]
  calc
    _ ≤ body 0*y^2+B*(pivot anchor*y^2) :=
      add_le_add (by simpa using mul_le_mul_of_nonneg_left y2 const0)
        (mul_le_mul_of_nonneg_left grow B0)
    _ = _ := by ring

private theorem eta_cap_from {anchor h etaCap : ℝ} (pos : 0 < anchor) (height : anchor ≤ h)
    (nonneg : 0 ≤ etaCap) (endpoint : (0.501:ℝ)/(0.4*(anchor*0.6931471803)) ≤ etaCap^2) :
    eta 0.4 (h*log 2) ≤ etaCap := by
  have lower : anchor*0.6931471803 ≤ h*log 2 :=
    mul_le_mul height Real.log_two_gt_d9.le (by norm_num) (pos.trans_le height).le
  unfold eta
  refine (sqrt_le_iff).mpr ⟨nonneg,?_⟩
  exact (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_left lower (by norm_num))).trans endpoint

private theorem eta_cap {h : ℝ} (height : 1027 ≤ h) : eta 0.4 (h*log 2) ≤ 0.0419461 :=
  eta_cap_from (by norm_num) height (by norm_num) (by norm_num)

private theorem eta_cap_1000 {h : ℝ} (height : 1000 ≤ h) : eta 0.4 (h*log 2) ≤ 0.0425086 :=
  eta_cap_from (by norm_num) height (by norm_num) (by norm_num)

private theorem decay_from {anchor h expCap : ℝ} (apos : 0 < anchor) (height : anchor ≤ h)
    (fast : (2:ℝ)/anchor+log 2*slope ≤ 0) (endpoint : dyad (slope*anchor+0.36) ≤ expCap) :
    (h/anchor)^2*dyad ((Y/2-1/4)*h-pivot h/2) ≤ expCap := by
  have anchored := FeeWeightedInverse.anchored (h₀:=anchor) (rate:=slope) apos height 2
    (by simpa using fast)
  have grow := mul_le_mul_of_nonneg_right anchored (dyad_pos (0.36:ℝ)).le
  have phase (x : ℝ) : (Y/2-1/4)*x-pivot x/2=slope*x+0.36 := by
    unfold slope pivot
    ring
  rw [phase,dyad_add,←mul_assoc]
  exact grow.trans (by rw [←dyad_add]; exact endpoint)

private theorem diagonal_cap_from {anchor h bodyCap etaCap expCap target : ℝ}
    (apos : 0 < anchor) (height : anchor ≤ h)
    (age : 0.72 ≤ pivot anchor) (storedBody : body (pivot anchor) ≤ bodyCap)
    (eta0Bound : 0 ≤ etaCap) (storedEta : (0.501:ℝ)/(0.4*(anchor*0.6931471803)) ≤ etaCap^2)
    (fast : (2:ℝ)/anchor+log 2*slope ≤ 0) (storedExp : dyad (slope*anchor+0.36) ≤ expCap)
    (scalar : (((31/250:ℝ)/0.56*0.6931471808/Y)*(6.27/4)*0.707107*1.421482*etaCap*bodyCap)*expCap ≤ target) :
    Vscale h*diagonalBudget h ≤ target := by
  have hp : 0 < h := apos.trans_le height
  have iroot : (0.4949:ℝ)^(-(1/2):ℝ) ≤ 1.421482 := by
    simpa only [neg_div,Nat.cast_ofNat,Nat.cast_one] using
      inverse_rpow_bound (x:=0.4949) (u:=1.421482) (m:=1) (n:=2)
        (by norm_num) (by norm_num) (by decide) (by norm_num)
  have root : sqrt (1/2:ℝ) ≤ 0.707107 := (sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  have logCap : log 2 ≤ 0.6931471808 := Real.log_two_lt_d9.le
  have scale : Vscale h*diagonalBudget h =
      ((31/250:ℝ)/0.56*log 2/Y)*(6.27/4)*sqrt (1/2:ℝ)*(0.4949:ℝ)^(-(1/2):ℝ)*
        eta 0.4 (h*log 2)*body (pivot h)*dyad ((Y/2-1/4)*h-pivot h/2) := by
    unfold Vscale diagonalBudget Y
    field_simp [hp.ne']
  rw [scale]
  let C : ℝ := ((31/250:ℝ)/0.56*0.6931471808/Y)*(6.27/4)*0.707107*1.421482*etaCap*bodyCap
  have F0 : 0 ≤ pivot h := by
    unfold pivot Y at age ⊢
    linarith only [age,height]
  have B0anchor : 0 ≤ body (pivot anchor) := by
    have F : 0 ≤ pivot anchor := by linarith only [age]
    unfold body c0 linear quadratic r0 r1 r2 g0 g1 g2 g3 q
    positivity
  have C0 : 0 ≤ C := by
    have storedBody0 := B0anchor.trans storedBody
    unfold C
    norm_num [Y]
    positivity
  have d0 := (dyad_pos ((Y/2-1/4)*h-pivot h/2)).le
  have eta0 : 0 ≤ eta 0.4 (h*log 2) := sqrt_nonneg _
  have B0 : 0 ≤ body (pivot h) := by
    unfold body c0 linear quadratic r0 r1 r2 g0 g1 g2 g3 q
    positivity
  calc
    _ ≤ ((31/250:ℝ)/0.56*0.6931471808/Y)*(6.27/4)*0.707107*1.421482*
          etaCap*(bodyCap*(h/anchor)^2)*dyad ((Y/2-1/4)*h-pivot h/2) := by
      have e := (body_scale_from apos height age).trans (mul_le_mul_of_nonneg_right storedBody (sq_nonneg _))
      have p := eta_cap_from apos height eta0Bound storedEta
      unfold Y at *
      gcongr
    _ = C*((h/anchor)^2*dyad ((Y/2-1/4)*h-pivot h/2)) := by unfold C; ring
    _ ≤ C*expCap := mul_le_mul_of_nonneg_left (decay_from apos height fast storedExp) C0
    _ ≤ _ := scalar

theorem pivot_lower_1000 {h : ℝ} (height : 1000 ≤ h) : 2.53 ≤ pivot h := by
  unfold pivot Y
  linarith only [height]

theorem pivot_lower_988 {h : ℝ} (height : 988 ≤ h) : 2.49 ≤ pivot h := by
  unfold pivot Y
  linarith only [height]

theorem diagonal_cap {h : ℝ} (height : 1027 ≤ h) :
    Vscale h*diagonalBudget h ≤ 0.001017 := by
  refine diagonal_cap_from (bodyCap:=780.302) (etaCap:=0.0419461) (expCap:=1/(2:ℝ)^14)
    (by norm_num) height (by norm_num [pivot,Y]) ?_ (by norm_num) (by norm_num) ?_ ?_ (by norm_num [Y])
  · norm_num [body,pivot,Y,c0,linear,quadratic,r0,r1,r2,g0,g1,g2,g3,q]
  · have down := mul_le_mul_of_nonpos_right Real.log_two_gt_d9.le (by norm_num [slope,Y] : slope≤0)
    norm_num [slope,Y] at down ⊢
    linarith only [down]
  · exact integer_dyad_bound (by norm_num [slope,Y])

theorem diagonal_cap_1000 {h : ℝ} (height : 1000 ≤ h) :
    Vscale h*diagonalBudget h ≤ 0.001322 := by
  refine diagonal_cap_from (bodyCap:=771.724) (etaCap:=0.0425086) (expCap:=0.000079131)
    (by norm_num) height (by norm_num [pivot,Y]) ?_ (by norm_num) (by norm_num) ?_ ?_ (by norm_num [Y])
  · norm_num [body,pivot,Y,c0,linear,quadratic,r0,r1,r2,g0,g1,g2,g3,q]
  · have down := mul_le_mul_of_nonpos_right Real.log_two_gt_d9.le (by norm_num [slope,Y] : slope≤0)
    norm_num [slope,Y] at down ⊢
    linarith only [down]
  · exact (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num [slope,Y] : slope*1000+0.36 ≤ -13.62540273)).trans
      (dyad_bound (-13.62540273) 0.000079131 (by norm_num) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))

private def volumeConstant (anchor : ℝ) : ℝ := (31/250)/0.56*(anchor*0.6931471808)

private theorem L_cap {anchor h : ℝ} (apos : 0 < anchor) (height : anchor ≤ h) :
    Vscale h ≤ volumeConstant anchor*(h/anchor) := by
  unfold Vscale
  have h0 : 0 ≤ h := (apos.trans_le height).le
  have x := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le h0
  calc
    _ ≤ (31/250:ℝ)/0.56*(h*0.6931471808) := mul_le_mul_of_nonneg_left x (by norm_num)
    _ = _ := by unfold volumeConstant; field_simp [apos.ne']

private theorem anchored_offset {anchor h rate offset : ℝ}
    (apos : 0 < anchor) (height : anchor ≤ h) (n : ℕ)
    (fast : (n:ℝ)/anchor+log 2*rate ≤ 0) :
    (h/anchor)^n*dyad (rate*h+offset) ≤ dyad (rate*anchor+offset) := by
  have cap := FeeWeightedInverse.anchored apos height n fast
  rw [dyad_add,dyad_add,←mul_assoc]
  exact mul_le_mul_of_nonneg_right cap (dyad_pos _).le

private theorem positive_cap_from {anchor h etaCap expCap target : ℝ}
    (apos : 0 < anchor) (height : anchor ≤ h) (fast : (1:ℝ)/anchor+log 2*(-0.025) ≤ 0)
    (eta0Bound : 0 ≤ etaCap) (storedEta : (0.501:ℝ)/(0.4*(anchor*0.6931471803)) ≤ etaCap^2)
    (endpoint : dyad (-0.025*anchor+1/2) ≤ expCap)
    (scalar : (volumeConstant anchor*etaCap*0.1584*2*24.6*1.414214*2.40910*3.41422)*expCap ≤ target) :
    Vscale h*positiveBudget h ≤ target := by
  have decay := anchored_offset (rate := -0.025) (offset := 1/2) apos height 1 (by simpa only [Nat.cast_one] using fast)
  rw [pow_one] at decay
  have eta := eta_cap_from apos height eta0Bound storedEta
  have eta0 : 0 ≤ PureMarkRay1230.eta 0.4 (h*log 2) := sqrt_nonneg _
  have rt : sqrt (2:ℝ) ≤ 1.414214 := (sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  have lam : (0.4949:ℝ)^(-(5/4):ℝ) ≤ 2.40910 :=
    by simpa only [neg_div,Nat.cast_ofNat] using
      inverse_rpow_bound (x:=0.4949) (u:=2.40910) (m:=5) (n:=4)
        (by norm_num) (by norm_num) (by decide) (by norm_num)
  have g : PrefixCrossedMomentsAudit.G (1/2) ≤ 3.41422 := by
    simpa only [PrefixCrossedMomentsAudit.G,dyad,neg_div] using PrefixCrossedConstantsAudit.geometric_half
  have g0 : 0 ≤ PrefixCrossedMomentsAudit.G (1/2) := by
    unfold PrefixCrossedMomentsAudit.G
    have x : dyad (-(1/2:ℝ)) < 1 := (rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
      (by norm_num : (-(1/2:ℝ))<0)).trans_eq (rpow_zero _)
    exact inv_nonneg.mpr (sub_nonneg.mpr x.le)
  let C : ℝ := volumeConstant anchor*etaCap*0.1584*2*24.6*1.414214*2.40910*3.41422
  have C0 : 0 ≤ C := by unfold C volumeConstant; positivity
  have ex0 := (dyad_pos (-0.025*h+1/2)).le
  have vc0 : 0 ≤ volumeConstant anchor := by unfold volumeConstant; positivity
  have h0 : 0 ≤ h := (apos.trans_le height).le
  calc
    _ ≤ (volumeConstant anchor*(h/anchor))*(etaCap*0.1584*2*24.6*1.414214*2.40910*3.41422*dyad (-0.025*h+1/2)) := by
      unfold positiveBudget
      have L := L_cap apos height
      gcongr
    _ = C*((h/anchor)*dyad (-0.025*h+1/2)) := by unfold C; ring
    _ ≤ C*expCap := mul_le_mul_of_nonneg_left (decay.trans endpoint) C0
    _ ≤ _ := scalar

theorem positive_cap {h : ℝ} (height : 1027 ≤ h) : Vscale h*positiveBudget h ≤ 0.0000159 := by
  refine positive_cap_from (etaCap:=0.0419461) (expCap:=2.65e-8) (by norm_num) height
    (by linarith only [Real.log_two_gt_d9]) (by norm_num) (by norm_num) ?_ (by norm_num [volumeConstant])
  exact dyad_bound (-25.175) 2.65e-8 (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem positive_cap_1000 {h : ℝ} (height : 1000 ≤ h) : Vscale h*positiveBudget h ≤ 0.0000251 := by
  refine positive_cap_from (etaCap:=0.0425086) (expCap:=4.214685e-8) (by norm_num) height
    (by linarith only [Real.log_two_gt_d9]) (by norm_num) (by norm_num) ?_ (by norm_num [volumeConstant])
  exact dyad_bound (-24.5) 4.214685e-8 (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem inverse_cap_from {anchor h etaCap expCap₁ expCap₂ target : ℝ}
    (apos : 0 < anchor) (height : anchor ≤ h)
    (fast₁ : (1:ℝ)/anchor+log 2*(-0.05) ≤ 0) (fast₂ : (2:ℝ)/anchor+log 2*(-0.075) ≤ 0)
    (eta0Bound : 0 ≤ etaCap) (storedEta : (0.501:ℝ)/(0.4*(anchor*0.6931471803)) ≤ etaCap^2)
    (e1 : dyad (-0.05*anchor) ≤ expCap₁) (e2 : dyad (-0.075*anchor) ≤ expCap₂)
    (scalar : (volumeConstant anchor*etaCap)*(1000*expCap₁+(300*(anchor+1))*expCap₂) ≤ target) :
    Vscale h*inverseBudget h ≤ target := by
  let y := h/anchor
  have d1 := FeeWeightedInverse.anchored (h₀ := anchor) (rate := -0.05) apos height 1
    (by simpa only [Nat.cast_one] using fast₁)
  rw [pow_one] at d1
  have d2 := FeeWeightedInverse.anchored (h₀ := anchor) (rate := -0.075) apos height 2
    fast₂
  have grow : h+1 ≤ (anchor+1)*y := by unfold y; have le := (one_le_div apos).mpr height; field_simp [apos.ne']; linarith only [height]
  have L := L_cap apos height
  have eta := eta_cap_from apos height eta0Bound storedEta
  have eta0 : 0 ≤ PureMarkRay1230.eta 0.4 (h*log 2) := sqrt_nonneg _
  have vc0 : 0 ≤ volumeConstant anchor := by unfold volumeConstant; positivity
  have h0 : 0 ≤ h := (apos.trans_le height).le
  have y0 : 0 ≤ y := by unfold y; positivity
  have d10 := (dyad_pos (-0.05*h)).le
  have d20 := (dyad_pos (-0.075*h)).le
  let C : ℝ := volumeConstant anchor*etaCap
  have C0 : 0 ≤ C := by unfold C volumeConstant; positivity
  calc
    _ ≤ (volumeConstant anchor*y)*(etaCap*(1000*dyad (-0.05*h)+300*((anchor+1)*y)*dyad (-0.075*h))) := by
      unfold inverseBudget
      gcongr
    _ = C*(1000*(y*dyad (-0.05*h))+(300*(anchor+1))*(y^2*dyad (-0.075*h))) := by unfold C; ring
    _ ≤ C*(1000*expCap₁+(300*(anchor+1))*expCap₂) := by
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) C0
      · exact mul_le_mul_of_nonneg_left (d1.trans e1) (by norm_num)
      · exact mul_le_mul_of_nonneg_left (d2.trans e2) (by positivity)
    _ ≤ _ := scalar

theorem inverse_cap {h : ℝ} (height : 1027 ≤ h) : Vscale h*inverseBudget h ≤ 3e-12 := by
  refine inverse_cap_from (etaCap:=0.0419461) (expCap₁:=1/(2:ℝ)^51) (expCap₂:=1/(2:ℝ)^77)
    (by norm_num) height (by linarith only [Real.log_two_gt_d9]) (by linarith only [Real.log_two_gt_d9])
    (by norm_num) (by norm_num) (integer_dyad_bound (by norm_num)) (integer_dyad_bound (by norm_num))
    (by norm_num [volumeConstant])

theorem inverse_cap_1000 {h : ℝ} (height : 1000 ≤ h) : Vscale h*inverseBudget h ≤ 7e-12 := by
  refine inverse_cap_from (etaCap:=0.0425086) (expCap₁:=1/(2:ℝ)^50) (expCap₂:=1/(2:ℝ)^75)
    (by norm_num) height (by linarith only [Real.log_two_gt_d9]) (by linarith only [Real.log_two_gt_d9])
    (by norm_num) (by norm_num) (integer_dyad_bound (by norm_num)) (integer_dyad_bound (by norm_num))
    (by norm_num [volumeConstant])

private theorem thin_cap_from {anchor h expCap target : ℝ}
    (apos : 0 < anchor) (height : anchor ≤ h) (fast : (1:ℝ)/anchor+log 2*(2*Y-1) ≤ 0)
    (endpoint : dyad ((2*Y-1)*anchor) ≤ expCap)
    (scalar : (volumeConstant anchor*(128/(0.4949:ℝ)^2))*expCap ≤ target) :
    Vscale h*thinBudget h ≤ target := by
  have decay := FeeWeightedInverse.anchored (h₀:=anchor) (rate:=2*Y-1) apos height 1 (by simpa only [Nat.cast_one] using fast)
  rw [pow_one] at decay
  have d0 := (dyad_pos ((2*Y-1)*h)).le
  let C : ℝ := volumeConstant anchor*(128/(0.4949:ℝ)^2)
  have C0 : 0 ≤ C := by unfold C volumeConstant; positivity
  calc
    _ ≤ (volumeConstant anchor*(h/anchor))*thinBudget h := mul_le_mul_of_nonneg_right (L_cap apos height) (by unfold thinBudget; positivity)
    _ = C*((h/anchor)*dyad ((2*Y-1)*h)) := by unfold C thinBudget; ring
    _ ≤ C*expCap := mul_le_mul_of_nonneg_left (decay.trans endpoint) C0
    _ ≤ _ := scalar

theorem thin_cap {h : ℝ} (height : 1027 ≤ h) : Vscale h*thinBudget h ≤ 8e-11 := by
  refine thin_cap_from (expCap:=1/(2:ℝ)^50) (by norm_num) height
    (by unfold Y; linarith only [Real.log_two_gt_d9])
    (integer_dyad_bound (by norm_num [Y])) (by norm_num [volumeConstant])

theorem thin_cap_1000 {h : ℝ} (height : 1000 ≤ h) : Vscale h*thinBudget h ≤ 2e-10 := by
  refine thin_cap_from (expCap:=1/(2:ℝ)^49) (by norm_num) height
    (by unfold Y; linarith only [Real.log_two_gt_d9])
    (integer_dyad_bound (by norm_num [Y])) (by norm_num [volumeConstant])

/-- All four pure-mark fees at the same lower endpoint. -/
theorem budget_cap_988 {h : ℝ} (height : 988 ≤ h) :
    Vscale h*(diagonalBudget h+positiveBudget h+inverseBudget h+thinBudget h) ≤ 0.001518 := by
  have diag : Vscale h*diagonalBudget h ≤ 0.001486 := by
    refine diagonal_cap_from (bodyCap:=768) (etaCap:=0.042766) (expCap:=0.0000889)
      (by norm_num) height (by norm_num [pivot,Y]) ?_ (by norm_num) (by norm_num) ?_ ?_ (by norm_num [Y])
    · norm_num [body,pivot,Y,c0,linear,quadratic,r0,r1,r2,g0,g1,g2,g3,q]
    · have down := mul_le_mul_of_nonpos_right Real.log_two_gt_d9.le (by norm_num [slope,Y] : slope≤0)
      norm_num [slope,Y] at down ⊢
      linarith only [down]
    · exact (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by norm_num [slope,Y] : slope*988+0.36 ≤ -13.45757790)).trans
        (dyad_bound (-13.45757790) 0.0000889 (by norm_num) (by decide +kernel)
          (by decide +kernel) (by decide +kernel))
  have pos : Vscale h*positiveBudget h ≤ 0.000031 := by
    refine positive_cap_from (etaCap:=0.042766) (expCap:=5.19e-8) (by norm_num) height
      (by linarith only [Real.log_two_gt_d9]) (by norm_num) (by norm_num) ?_ (by norm_num [volumeConstant])
    exact dyad_bound (-24.2) 5.19e-8 (by norm_num) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have inv : Vscale h*inverseBudget h ≤ 2e-11 :=
    inverse_cap_from (etaCap:=0.042766) (expCap₁:=1/(2:ℝ)^49) (expCap₂:=1/(2:ℝ)^74)
      (by norm_num) height (by linarith only [Real.log_two_gt_d9]) (by linarith only [Real.log_two_gt_d9])
      (by norm_num) (by norm_num) (integer_dyad_bound (by norm_num)) (integer_dyad_bound (by norm_num))
      (by norm_num [volumeConstant])
  have thin : Vscale h*thinBudget h ≤ 4e-10 :=
    thin_cap_from (expCap:=1/(2:ℝ)^48) (by norm_num) height
      (by unfold Y; linarith only [Real.log_two_gt_d9])
      (integer_dyad_bound (by norm_num [Y])) (by norm_num [volumeConstant])
  simp only [mul_add]
  linarith only [diag,pos,inv,thin]

#print axioms positive_cap
#print axioms inverse_cap
#print axioms thin_cap
#print axioms pivot_lower
#print axioms diagonal_cap

end
end OppermannP2.TaperedPureScalar1027
