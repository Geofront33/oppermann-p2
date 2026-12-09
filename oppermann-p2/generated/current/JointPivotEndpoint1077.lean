import JointPivotLossMoment1077
import CompleteSincUniformExtras

/-! The two loss moments pay the complete sinc kernel on the whole
1077 ray using the height dependence of their respective short caps. -/

namespace OppermannP2.JointPivotEndpoint1077

open Finset Real
open LegendreP2.FullScore (Cell)
open TentTailCount (logReference)
open TailHeight (height2 height2_log)
open PrefixCrossedMomentsAudit (dyad)
open ShiftedTailTransport (comparisonAddressSize)
open ScoreSieveWordMasks (comparisonCost)
open HeadTailBoxKernel (tailFee)
open CompleteSincShellRay (fee)
open CompleteSincShellPayment (positiveDyad)
open private fee_growth fee_nonneg from CompleteSincShellRay
open private pay_with from CompleteSincUniformExtras
open private dyad_pos dyad_add from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private dyad_bound from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit
open scoped Classical

noncomputable section

def budget (h unchecked checked : ℝ) : ℝ :=
  80*(unchecked*dyad (-0.0208*h)+checked*dyad (-0.0296*h))

def endpointCharge (unchecked checked : ℝ) : ℝ := 3.015*unchecked+0.00423*checked

/-- The comparison fee grows at most cubically and the volume
normalization linearly. Both exponential rates cover that growth. -/
theorem normalized {n : ℕ} (height : 1077 ≤ height2 n) {u c : ℝ}
    (u0 : 0 ≤ u) (c0 : 0 ≤ c) :
    ((31/250:ℝ)/0.56)*logReference n*fee n*budget (height2 n) u c ≤ endpointCharge u c := by
  let h := height2 n
  let y := h/1077
  let W : ℝ := (31/250)/0.56*746.52*(1.644*5.441*11.882^2)
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ) ≤ 1077).trans height
  have y0 : 0 ≤ y := by unfold y; positivity
  have Vnorm : ((31/250:ℝ)/0.56)*logReference n*fee n ≤ W*y^4 := by
    have logCap : logReference n ≤ 746.52*y := by
      rw [←height2_log]
      change h*log 2 ≤ 746.52*y
      have q := mul_le_mul_of_nonneg_left log_two_lt_d9.le h0
      unfold y
      linarith only [q,h0]
    calc
      _ ≤ ((31/250:ℝ)/0.56)*(746.52*y)*((1.644*5.441*11.882^2)*y^3) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left logCap (by norm_num))
          (fee_growth height) (fee_nonneg n) (by positivity)
      _ = _ := by unfold W; ring
  have uDy : y^4*dyad (-0.0208*h) ≤ dyad (-0.0208*1077) :=
    FeeWeightedInverse.anchored (by norm_num) height 4 (by norm_num; linarith only [log_two_gt_d9])
  have cDy : y^4*dyad (-0.0296*h) ≤ dyad (-0.0296*1077) :=
    FeeWeightedInverse.anchored (by norm_num) height 4 (by norm_num; linarith only [log_two_gt_d9])
  have uDy0 : dyad (-0.0208*1077) ≤ 1.805e-7 :=
    dyad_bound (-22.4016) 1.805e-7 (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have cDy0 : dyad (-0.0296*1077) ≤ 2.532e-10 :=
    dyad_bound (-31.8792) 2.532e-10 (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have B0 : 0 ≤ budget h u c := by unfold budget; positivity [dyad_pos (-0.0208*h),dyad_pos (-0.0296*h)]
  have uCost : W*80*(y^4*dyad (-0.0208*h)) ≤ 3.015 :=
    (mul_le_mul_of_nonneg_left (uDy.trans uDy0) (by unfold W; positivity)).trans
      (by unfold W; norm_num)
  have cCost : W*80*(y^4*dyad (-0.0296*h)) ≤ 0.00423 :=
    (mul_le_mul_of_nonneg_left (cDy.trans cDy0) (by unfold W; positivity)).trans
      (by unfold W; norm_num)
  calc
    _ ≤ W*y^4*budget h u c := mul_le_mul_of_nonneg_right Vnorm B0
    _ = (W*80*(y^4*dyad (-0.0208*h)))*u+(W*80*(y^4*dyad (-0.0296*h)))*c := by unfold budget; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right uCost u0) (mul_le_mul_of_nonneg_right cCost c0)

private theorem read_moment (T : Finset Cell) (w : Cell → ℝ) (h : ℝ) :
    (∑ x∈T,w x*positiveDyad h x) =
      dyad (-(3/8:ℝ)*h)*(∑ x∈T,w x*dyad ((x.1:ℝ)/2+x.2)) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  unfold positiveDyad
  rw [show (1/2:ℝ)*x.1+x.2-(3/8:ℝ)*h = -(3/8:ℝ)*h+((x.1:ℝ)/2+x.2) by ring,dyad_add]
  ring

theorem paid_from_moments {n : ℕ} {r V P cap u c : ℝ} (height : 1077 ≤ height2 n)
    (r0 : 0 ≤ r) (volume : 0.56 ≤ V*((31/250:ℝ)*logReference n)) (u0 : 0 ≤ u) (c0 : 0 ≤ c)
    (T : Finset Cell) (wU wC : Cell → ℝ)
    (momentU : (∑ x∈T,wU x*dyad ((x.1:ℝ)/2+x.2)) ≤ dyad (0.3542*height2 n)*u)
    (momentC : (∑ x∈T,wC x*dyad ((x.1:ℝ)/2+x.2)) ≤ dyad (0.3454*height2 n)*c)
    (raw : P ≤ 1.644*80*((∑ x∈T,wU x*positiveDyad (height2 n) x)+
      ∑ x∈T,wC x*positiveDyad (height2 n) x))
    (endpoint : endpointCharge u c ≤ cap) :
    tailFee 1 (comparisonCost (comparisonAddressSize n))*r*P ≤ cap*(r*V) := by
  let h := height2 n
  have b0 : 0 ≤ budget h u c := by unfold budget; positivity [dyad_pos (-0.0208*h),dyad_pos (-0.0296*h)]
  apply pay_with height r0 b0 volume _ ((normalized height u0 c0).trans endpoint)
  have useU := mul_le_mul_of_nonneg_left momentU (dyad_pos (-(3/8:ℝ)*h)).le
  have useC := mul_le_mul_of_nonneg_left momentC (dyad_pos (-(3/8:ℝ)*h)).le
  have ufit : (∑ x∈T,wU x*positiveDyad h x) ≤ u*dyad (-0.0208*h) := by
    rw [read_moment]
    refine useU.trans_eq ?_
    rw [←mul_assoc,←dyad_add,mul_comm]
    congr 2
    ring
  have cfit : (∑ x∈T,wC x*positiveDyad h x) ≤ c*dyad (-0.0296*h) := by
    rw [read_moment]
    refine useC.trans_eq ?_
    rw [←mul_assoc,←dyad_add,mul_comm]
    congr 2
    ring
  exact raw.trans ((mul_le_mul_of_nonneg_left (add_le_add ufit cfit) (by norm_num)).trans_eq (by
    unfold budget
    ring))

#print axioms normalized
#print axioms paid_from_moments

end
end OppermannP2.JointPivotEndpoint1077
