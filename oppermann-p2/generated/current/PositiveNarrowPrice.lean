import PositiveNarrowVector
import FeeWeightedInverse
import Batteries.Tactic.OpenPrivate

namespace OppermannP2.PositiveNarrowPrice

open Real
open Finset
open LegendreP2.FullScore (Cell)
open PrefixCrossedMomentsAudit (dyad)
open ScoreSieveDirectedTranscendentals (log_bounds logUpper)
open private dyad_pos dyad_add from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private dyad_bound inverse_rpow_bound from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit

noncomputable section

def paddedJ (h : ℝ) : ℝ :=
  ScoreSieveWordMasks.comparisonCost (max (1104*(h*log 2)+4) 1000000)

def fee (h : ℝ) : ℝ := 1.644*HeadTailBoxKernel.tailFee 1 (paddedJ h)

def positiveBudget (h : ℝ) : ℝ :=
  24.6*sqrt 2*(0.4949:ℝ)^(-5/4:ℝ)*dyad (-0.0208*h)*PrefixCrossedMomentsAudit.G (1/2)*0.001345

private theorem comparison_growth {h : ℝ} (height : 1230 ≤ h) :
    paddedJ h ≤ 5.441*(h/1230) := by
  let y := h/1230
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ)<1230)).mpr height
  have scale : h*log 2 = (1230*log 2)*y := by unfold y; ring
  have upper : (1104:ℝ)*(1230*log 2)+4 ≤ 1000000 := by
    linarith only [Real.log_two_lt_d9]
  have size : max (1104*(h*log 2)+4) 1000000 ≤ 1000000*y := by
    apply max_le
    · rw [scale]
      have mul := mul_le_mul_of_nonneg_right upper (zero_le_one.trans y1)
      linarith only [mul,y1]
    · linarith only [y1]
  have bound := log_le_log (lt_of_lt_of_le (by norm_num : (0:ℝ)<1000000) (le_max_right _ _)) size
  rw [log_mul (by norm_num : (1000000:ℝ)≠0) (lt_of_lt_of_le zero_lt_one y1).ne'] at bound
  have logCheck : logUpper 1000000 19 20 ≤ (13.815625:ℚ) := by decide +kernel
  have logCap : log (1000000:ℝ) ≤ 13.815625 := by
    have checked := (log_bounds (1000000:ℚ) 19 20 (by decide)).2
    norm_num only [Rat.cast_ofNat] at checked
    have cap := (Rat.cast_le (K:=ℝ)).mpr logCheck
    exact checked.trans (by simpa only [show ((13.815625:ℚ):ℝ) = 13.815625 by norm_num] using cap)
  have concave := log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one y1)
  unfold paddedJ ScoreSieveWordMasks.comparisonCost
  change 1.02+0.32*log (max (1104*(h*log 2)+4) 1000000) ≤ 5.441*y
  linarith only [bound,logCap,concave,y1]

private theorem comparison_nonneg (h : ℝ) : 0 ≤ paddedJ h := by
  unfold paddedJ ScoreSieveWordMasks.comparisonCost
  have log0 := log_nonneg ((by norm_num : (1:ℝ)≤1000000).trans
    (le_max_right (1104*(h*log 2)+4) 1000000))
  positivity

private theorem fee_growth {h : ℝ} (height : 1230 ≤ h) :
    fee h ≤ (1.644*5.441*11.882^2)*(h/1230)^3 := by
  let y := h/1230
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ)<1230)).mpr height
  have x0 := comparison_nonneg h
  have x := comparison_growth height
  change paddedJ h ≤ 5.441*y at x
  have inner : 2*paddedJ h+1 ≤ 11.882*y := by linarith only [x,y1]
  change 1.644*(paddedJ h*(2*paddedJ h+1)^2) ≤ _
  calc
    _ ≤ 1.644*((5.441*y)*(11.882*y)^2) := by gcongr
    _ = _ := by ring

/-- One price for the full ray, retaining the old positive-frequency
curvature coefficient and the exact padded comparison fee. -/
theorem normalized_price {h : ℝ} (height : 1230 ≤ h) :
    (31/250:ℝ)/0.56*(h*log 2)*fee h*positiveBudget h ≤ 0.001825 := by
  let y := h/1230
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ)≤1230).trans height
  have y0 : 0 ≤ y := div_nonneg h0 (by norm_num)
  have Lcap : h*log 2 ≤ 852.572*y := by
    have upper := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le h0
    unfold y
    linarith only [upper,h0]
  have J := fee_growth height
  have fee0 : 0 ≤ fee h := by
    have := comparison_nonneg h
    change 0 ≤ 1.644*(paddedJ h*(2*paddedJ h+1)^2)
    positivity
  have sqrt2 : sqrt (2:ℝ) ≤ 1.414213563 := (sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  have radius : (0.4949:ℝ)^(-5/4:ℝ) ≤ 2.40910 :=
    inverse_rpow_bound (x:=0.4949) (u:=2.40910) (m:=5) (n:=4)
      (by norm_num) (by norm_num) (by decide) (by norm_num)
  have G := PrefixCrossedConstantsAudit.geometric_half
  have G0 : 0 ≤ PrefixCrossedMomentsAudit.G (1/2) := by
    unfold PrefixCrossedMomentsAudit.G
    have t : dyad (-(1/2:ℝ)) < 1 :=
      (rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) (by norm_num)).trans_eq (rpow_zero _)
    exact inv_nonneg.mpr (sub_nonneg.mpr t.le)
  have decay : y^4*dyad (-0.0208*h) ≤ dyad (-0.0208*1230) :=
    FeeWeightedInverse.anchored (by norm_num) height 4 (by linarith only [Real.log_two_gt_d9])
  have anchor : dyad (-0.0208*1230) ≤ 0.000000019883 :=
    dyad_bound (-25.584) 0.000000019883 (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let C : ℝ := (31/250)/0.56*852.572*(1.644*5.441*11.882^2)*24.6*1.414213563*2.40910*3.41422*0.001345
  have C0 : 0 ≤ C := by unfold C; norm_num
  calc
    _ ≤ (31/250:ℝ)/0.56*(852.572*y)*((1.644*5.441*11.882^2)*y^3)*
        (24.6*1.414213563*2.40910*dyad (-0.0208*h)*3.41422*0.001345) := by
      have geom : PrefixCrossedMomentsAudit.G (1/2) ≤ 3.41422 := by
        simpa only [PrefixCrossedMomentsAudit.G,dyad,neg_div] using G
      have d0 := (dyad_pos (-0.0208*h)).le
      unfold positiveBudget
      gcongr
    _ = C*(y^4*dyad (-0.0208*h)) := by unfold C; ring
    _ ≤ C*0.000000019883 := mul_le_mul_of_nonneg_left (decay.trans anchor) C0
    _ ≤ _ := by unfold C; norm_num

theorem summed_price {h r V : ℝ} (height : 1230 ≤ h)
    (radius : (0.4949:ℝ)*dyad (h/2) ≤ r) (volume : 0.56 ≤ V*((31/250:ℝ)*(h*log 2)))
    (T : Finset Cell) (weight : Cell → ℝ) (w0 : ∀ x∈T, 0 ≤ weight x)
    (valid : ∀ x∈T,(x.2:ℝ) ≤ 0.1584*h ∧ (x.1:ℝ)+x.2 ≤ 0.55*h)
    (cap : ∀ x∈T, let k := ⌊0.1584*h-(x.2:ℝ)⌋₊
      weight x ≤ if k<42 then (PositiveNarrowVector.density k:ℝ)*
        (if ⌊0.55*h-(x.2:ℝ)-(x.1:ℝ)⌋₊ < 16 then (PositiveNarrowVector.energy k:ℝ) else 1) else 1) :
    fee h*r*(∑ x∈T,ShiftedIdentityTensor.positivePrice (2^x.1) (2^x.2) (dyad h) r (weight x)) ≤
      0.001825*(r*V) := by
  let p (x : Cell) := ShiftedIdentityTensor.positivePrice (2^x.1) (2^x.2) (dyad h) r (weight x)
  let M (x : Cell) := weight x*dyad ((x.1:ℝ)/2+x.2)
  let F := ShiftedIdentityMoments.positiveFactor 0.4949 h
  have r0 := (mul_pos (by norm_num : (0:ℝ)<0.4949) (dyad_pos (h/2))).le.trans radius
  have V0 : 0 ≤ V := by
    have pos : 0 < V*((31/250:ℝ)*(h*log 2)) := (by norm_num : (0:ℝ)<0.56).trans_le volume
    have h0 : 0 ≤ h := (by norm_num : (0:ℝ)≤1230).trans height
    exact (pos_of_mul_pos_left pos (by positivity)).le
  have f0 : 0 ≤ fee h := by
    have := comparison_nonneg h
    change 0 ≤ 1.644*(paddedJ h*(2*paddedJ h+1)^2)
    positivity
  have F0 : 0 ≤ F := by
    unfold F ShiftedIdentityMoments.positiveFactor
    have := (dyad_pos (-3*h/8)).le
    positivity
  have priced : (∑ x∈T,p x) ≤ positiveBudget h := by
    calc
      _ ≤ ∑ x∈T,F*M x := by
        apply sum_le_sum
        intro x hx
        simpa only [p,F,M,ShiftedIdentityMoments.positiveMoment,show ∀ t:ℝ,(1/2:ℝ)*t=t/2 by intro t; ring]
          using ShiftedIdentityMoments.positive_le x (by norm_num) (w0 x hx) radius
      _ ≤ F*(dyad (0.3542*h)*PrefixCrossedMomentsAudit.G (1/2)*0.001345) := by
        rw [←mul_sum]
        exact mul_le_mul_of_nonneg_left (PositiveNarrowVector.occupied_sum T valid weight cap) F0
      _ = _ := by
        unfold F ShiftedIdentityMoments.positiveFactor positiveBudget
        rw [show -0.0208*h= -3*h/8+0.3542*h by ring,dyad_add]
        ring
  have pb0 : 0 ≤ positiveBudget h := by
    have mz : 0 ≤ ∑ x∈T,p x := by
      apply sum_nonneg
      intro x hx
      unfold p ShiftedIdentityTensor.positivePrice ScoreSieveFrequencyBoxExperiment.positive
      have := dyad_pos h
      have := w0 x hx
      positivity
    exact mz.trans priced
  have vs : (1:ℝ) ≤ V*((31/250:ℝ)/0.56*(h*log 2)) := by linarith only [volume]
  change fee h*r*(∑ x∈T,p x) ≤ _
  calc
    _ ≤ fee h*r*positiveBudget h := mul_le_mul_of_nonneg_left priced (mul_nonneg f0 r0)
    _ ≤ (fee h*r*positiveBudget h)*(V*((31/250:ℝ)/0.56*(h*log 2))) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left vs (mul_nonneg (mul_nonneg f0 r0) pb0)
    _ = ((31/250:ℝ)/0.56*(h*log 2)*fee h*positiveBudget h)*(r*V) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (normalized_price height) (mul_nonneg r0 V0)

#print axioms normalized_price
#print axioms summed_price

end
end OppermannP2.PositiveNarrowPrice
