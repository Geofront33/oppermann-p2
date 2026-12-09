import PureMarkCubicMoment
import PureMarkRay1230
import Batteries.Tactic.OpenPrivate

/-! Outward constants for the single-anchor pure-mark ray. -/

namespace OppermannP2.PureMarkEndpointPrices

open Finset Real
open PrefixCrossedMomentsAudit (dyad)
open PureMarkRay1230 (eta)
open PureMarkCubicMoment (c0 c1 c2 c3 g0 g1 g2 g3 r0 r1 r2 q)
open private dyad_pos dyad_add from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private dyad_bound rpow_bound inverse_rpow_bound from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit

noncomputable section

def Y : ℝ := 125/263
def heightGap (h : ℝ) : ℝ := (Y+1/2-28/29)*h-2.16
def Vscale (h : ℝ) : ℝ := (31/250)/0.56*(h*log 2)

theorem height_gap_lower {h : ℝ} (height : 1077 ≤ h) : 8 ≤ heightGap h := by
  unfold heightGap Y
  linarith only [height]

private theorem eta_cap {h : ℝ} (height : 1077 ≤ h) : eta 0.4 (h*log 2) ≤ 0.040961 := by
  have lower : (1077:ℝ)*0.6931471803 ≤ h*log 2 :=
    mul_le_mul height Real.log_two_gt_d9.le (by norm_num) (by linarith only [height])
  unfold eta
  refine (sqrt_le_iff).mpr ⟨by norm_num,?_⟩
  exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0:ℝ)<0.4*(1077*0.6931471803))
    (mul_le_mul_of_nonneg_left lower (by norm_num))).trans (by norm_num)

private def volumeConstant : ℝ := (31/250)/0.56*(1077*0.6931471808)

private theorem L_cap {h : ℝ} (height : 1077 ≤ h) : Vscale h ≤ volumeConstant*(h/1077) := by
  unfold Vscale
  have h0 : 0 ≤ h := by linarith only [height]
  have x := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le h0
  calc
    _ ≤ (31/250:ℝ)/0.56*(h*0.6931471808) := mul_le_mul_of_nonneg_left x (by norm_num)
    _ = _ := by unfold volumeConstant; ring

def diagonalBudget (h : ℝ) : ℝ :=
  (6.27/4)*sqrt (1/2:ℝ)*(0.4949:ℝ)^(-(1/2):ℝ)*eta 0.4 (h*log 2)/(Y*h)*
    dyad 1.08*(c0 (heightGap h)+2*heightGap h*2.27*1.547)*dyad (-(1/58:ℝ)*h)

def positiveBudget (h : ℝ) : ℝ :=
  eta 0.4 (h*log 2)*0.1584*2*24.6*sqrt 2*(0.4949:ℝ)^(-(5/4):ℝ)*
    PrefixCrossedMomentsAudit.G (1/2)*dyad (-0.025*h+1/2)

def inverseBudget (h : ℝ) : ℝ :=
  eta 0.4 (h*log 2)*(1000*dyad (-0.05*h)+300*(h+1)*dyad (-0.075*h))

def thinBudget (h : ℝ) : ℝ := 128/(0.4949:ℝ)^2*dyad ((2*Y-1)*h)

theorem diagonal_cap {h : ℝ} (height : 1077 ≤ h) : Vscale h*diagonalBudget h ≤ 0.0000655 := by
  let y := h/1077
  have hp : 0 < h := by linarith only [height]
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ)<1077)).mpr height
  have y0 : 0 ≤ y := zero_le_one.trans y1
  have age := height_gap_lower height
  have a0 : 0 ≤ heightGap h := by linarith only [age]
  have h_eq : h = 1077*y := by unfold y; ring
  have a_grow : heightGap h ≤ heightGap 1077*y^2 := by
    have sq : 0 ≤ (y-1)^2 := sq_nonneg _
    have c : 2.16 ≤ heightGap 1077 := by norm_num [heightGap,Y]
    have c0 : 0 ≤ heightGap 1077 := (by norm_num : (0:ℝ)≤2.16).trans c
    have exact : heightGap h = heightGap 1077*y+2.16*(y-1) := by rw [h_eq]; unfold heightGap; ring
    rw [exact]
    have enlarge := mul_le_mul_of_nonneg_right c (sub_nonneg.mpr y1)
    nlinarith only [enlarge,mul_nonneg c0 sq]
  have m0 : 0 ≤ c0 (heightGap h)+2*heightGap h*2.27*1.547 := by
    unfold c0 r0 r1 r2 g0 g1 g2 g3 q
    positivity
  have bound : c0 (heightGap h)+2*heightGap h*2.27*1.547 ≤ 577.142*y^2 := by
    have t : 1 ≤ y^2 := by nlinarith only [y1,mul_nonneg y0 (sub_nonneg.mpr y1)]
    have aa : heightGap h ≤ 8.360061*y^2 :=
      a_grow.trans (mul_le_mul_of_nonneg_right (by norm_num [heightGap,Y]) (sq_nonneg _))
    norm_num [c0,r0,r1,r2,g0,g1,g2,g3,q]
    nlinarith only [aa,t]
  have iroot : (0.4949:ℝ)^(-(1/2):ℝ) ≤ 1.421482 :=
    by simpa only [neg_div,Nat.cast_ofNat,Nat.cast_one] using
      inverse_rpow_bound (x:=0.4949) (u:=1.421482) (m:=1) (n:=2)
        (by norm_num) (by norm_num) (by decide) (by norm_num)
  have root : sqrt (1/2:ℝ) ≤ 0.707107 := (sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  have shift : dyad 1.08 ≤ 2.114037 := by
    unfold dyad
    convert rpow_bound (x:=2) (u:=2.114037) (m:=27) (n:=25)
      (by norm_num) (by norm_num) (by decide) (by norm_num) using 1 <;> norm_num
  have endpt : dyad (-(1/58:ℝ)*1077) ≤ 0.00000257149 :=
    dyad_bound (-18.56896551) 0.00000257149 (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have decay := FeeWeightedInverse.anchored (h₀:=1077) (rate:=-(1/58:ℝ)) (by norm_num) height 2
    (by linarith only [Real.log_two_gt_d9])
  have scale : Vscale h*diagonalBudget h =
      ((31/250:ℝ)/0.56*log 2/Y)*(6.27/4)*sqrt (1/2:ℝ)*(0.4949:ℝ)^(-(1/2):ℝ)*
        eta 0.4 (h*log 2)*dyad 1.08*(c0 (heightGap h)+2*heightGap h*2.27*1.547)*dyad (-(1/58:ℝ)*h) := by
    unfold Vscale diagonalBudget Y
    field_simp [hp.ne']
  rw [scale]
  let C : ℝ := ((31/250:ℝ)/0.56*0.6931471808/Y)*(6.27/4)*0.707107*1.421482*0.040961*2.114037*577.142
  have C0 : 0 ≤ C := by norm_num [C,Y]
  have d0 := (dyad_pos 1.08).le
  have d1 := (dyad_pos (-(1/58:ℝ)*h)).le
  have lp : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
  calc
    _ ≤ ((31/250:ℝ)/0.56*0.6931471808/Y)*(6.27/4)*0.707107*1.421482*0.040961*2.114037*
        (577.142*y^2)*dyad (-(1/58:ℝ)*h) := by
      have eta := eta_cap height
      have eta0 : 0 ≤ PureMarkRay1230.eta 0.4 (h*log 2) := sqrt_nonneg _
      have logCap := Real.log_two_lt_d9.le
      have yp : 0 < Y := by norm_num [Y]
      gcongr
    _ = C*(y^2*dyad (-(1/58:ℝ)*h)) := by unfold C; ring
    _ ≤ C*0.00000257149 := mul_le_mul_of_nonneg_left (decay.trans endpt) C0
    _ ≤ _ := by norm_num [C,Y]

private theorem anchored_offset {h rate offset : ℝ} (height : 1077 ≤ h) (n : ℕ)
    (fast : (n:ℝ)/1077+log 2*rate ≤ 0) :
    (h/1077)^n*dyad (rate*h+offset) ≤ dyad (rate*1077+offset) := by
  have cap := FeeWeightedInverse.anchored (by norm_num : (0:ℝ)<1077) height n fast
  rw [dyad_add,dyad_add,←mul_assoc]
  exact mul_le_mul_of_nonneg_right cap (dyad_pos _).le

theorem positive_cap {h : ℝ} (height : 1077 ≤ h) : Vscale h*positiveBudget h ≤ 0.00000682 := by
  have endpt : dyad (-0.025*1077+1/2) ≤ 1.11e-8 :=
    dyad_bound (-26.425) 1.11e-8 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have decay := anchored_offset (rate := -0.025) (offset := 1/2) height 1
    (by linarith only [Real.log_two_gt_d9])
  rw [pow_one] at decay
  have eta := eta_cap height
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
  let C : ℝ := volumeConstant*0.040961*0.1584*2*24.6*1.414214*2.40910*3.41422
  have C0 : 0 ≤ C := by norm_num [C,volumeConstant]
  have ex0 := (dyad_pos (-0.025*h+1/2)).le
  have vc0 : 0 ≤ volumeConstant := by norm_num [volumeConstant]
  have h0 : 0 ≤ h := by linarith only [height]
  calc
    _ ≤ (volumeConstant*(h/1077))*(0.040961*0.1584*2*24.6*1.414214*2.40910*3.41422*dyad (-0.025*h+1/2)) := by
      unfold positiveBudget
      have L := L_cap height
      gcongr
    _ = C*((h/1077)*dyad (-0.025*h+1/2)) := by unfold C; ring
    _ ≤ C*1.11e-8 := mul_le_mul_of_nonneg_left (decay.trans endpt) C0
    _ ≤ _ := by norm_num [C,volumeConstant]

theorem inverse_cap {h : ℝ} (height : 1077 ≤ h) : Vscale h*inverseBudget h ≤ 1e-11 := by
  let y := h/1077
  have d1 := FeeWeightedInverse.anchored (h₀ := 1077) (rate := -0.05) (by norm_num) height 1
    (by linarith only [Real.log_two_gt_d9])
  rw [pow_one] at d1
  have d2 := FeeWeightedInverse.anchored (h₀ := 1077) (rate := -0.075) (by norm_num) height 2
    (by linarith only [Real.log_two_gt_d9])
  have e1 : dyad (-0.05*1077) ≤ 7.33e-17 :=
    dyad_bound (-53.85) 7.33e-17 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e2 : dyad (-0.075*1077) ≤ 1e-24 := by
    have bound : dyad (-0.075*1077) ≤ dyad (-80) :=
      rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    refine bound.trans ?_
    unfold dyad
    rw [show (-80:ℝ)=((-80:ℤ):ℝ) by norm_num,rpow_intCast]
    norm_num
  have grow : h+1 ≤ 1078*y := by unfold y; linarith only [height]
  have L := L_cap height
  have eta := eta_cap height
  have eta0 : 0 ≤ PureMarkRay1230.eta 0.4 (h*log 2) := sqrt_nonneg _
  have vc0 : 0 ≤ volumeConstant := by norm_num [volumeConstant]
  have h0 : 0 ≤ h := by linarith only [height]
  have y0 : 0 ≤ y := by unfold y; positivity
  have d10 := (dyad_pos (-0.05*h)).le
  have d20 := (dyad_pos (-0.075*h)).le
  let C : ℝ := volumeConstant*0.040961
  have C0 : 0 ≤ C := by norm_num [C,volumeConstant]
  calc
    _ ≤ (volumeConstant*y)*(0.040961*(1000*dyad (-0.05*h)+300*(1078*y)*dyad (-0.075*h))) := by
      unfold inverseBudget
      gcongr
    _ = C*(1000*(y*dyad (-0.05*h))+(300*1078)*(y^2*dyad (-0.075*h))) := by unfold C; ring
    _ ≤ C*(1000*7.33e-17+(300*1078)*1e-24) := by
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) C0
      · exact mul_le_mul_of_nonneg_left (d1.trans e1) (by norm_num)
      · exact mul_le_mul_of_nonneg_left (d2.trans e2) (by norm_num)
    _ ≤ _ := by norm_num [C,volumeConstant]

theorem thin_cap {h : ℝ} (height : 1077 ≤ h) : Vscale h*thinBudget h ≤ 1e-11 := by
  have decay := FeeWeightedInverse.anchored (h₀:=1077) (rate:=2*Y-1) (by norm_num) height 1
    (by unfold Y; linarith only [Real.log_two_gt_d9])
  rw [pow_one] at decay
  have endpt : dyad ((2*Y-1)*1077) ≤ 9.43e-17 :=
    dyad_bound (-53.23574) 9.43e-17 (by norm_num [Y])
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have d0 := (dyad_pos ((2*Y-1)*h)).le
  let C : ℝ := volumeConstant*(128/(0.4949:ℝ)^2)
  have C0 : 0 ≤ C := by norm_num [C,volumeConstant]
  calc
    _ ≤ (volumeConstant*(h/1077))*thinBudget h := mul_le_mul_of_nonneg_right (L_cap height) (by unfold thinBudget; positivity)
    _ = C*((h/1077)*dyad ((2*Y-1)*h)) := by unfold C thinBudget; ring
    _ ≤ C*9.43e-17 := mul_le_mul_of_nonneg_left (decay.trans endpt) C0
    _ ≤ _ := by norm_num [C,volumeConstant]

#print axioms diagonal_cap
#print axioms positive_cap
#print axioms inverse_cap
#print axioms thin_cap

end
end OppermannP2.PureMarkEndpointPrices
