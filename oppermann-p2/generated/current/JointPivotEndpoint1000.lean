import JointPivotEndpoint1077
import CompleteSincUniformExtras1027
import CompleteComparisonPayment

/-! The two loss moments pay the complete sinc kernel on the whole
1000 ray using the height dependence of their respective short caps. -/

namespace OppermannP2.JointPivotEndpoint1000

open Finset Real
open CompleteComparisonPayment (fee_growth_at pay_with_log)
open LegendreP2.FullScore (Cell)
open TentTailCount (logReference)
open TailHeight (height2 height2_log)
open PrefixCrossedMomentsAudit (dyad)
open ShiftedTailTransport (comparisonAddressSize)
open ScoreSieveWordMasks (comparisonCost)
open private cost_nonneg from CompleteSincShellRay
open HeadTailBoxKernel (tailFee)
open CompleteSincShellRay (fee)
open CompleteSincShellPayment (positiveDyad)
open private fee_nonneg from CompleteSincShellRay
open private read_moment from JointPivotEndpoint1077
open private dyad_pos dyad_add from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private dyad_bound from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit
open scoped Classical

noncomputable section

def budget (h unchecked checked : ℝ) : ℝ :=
  80*(unchecked*dyad (-0.019375*h)+checked*dyad (-(17/600)*h))


theorem fee_growth {n : ℕ} (height : 1000 ≤ height2 n) :
    CompleteSincShellRay.fee n ≤ (1.644*5.441*11.882^2)*(height2 n/1000)^3 :=
  fee_growth_at (by norm_num) (by norm_num) height


private theorem pay_with {n : ℕ} {r V B P c : ℝ} (height : 1000 ≤ height2 n)
    (r0 : 0 ≤ r) (B0 : 0 ≤ B) (volume : 0.56 ≤ V*((31/250:ℝ)*logReference n))
    (sumBound : P ≤ 1.644*B)
    (credit : ((31/250:ℝ)/0.56)*logReference n*fee n*B ≤ c) :
    tailFee 1 (comparisonCost (ShiftedTailTransport.comparisonAddressSize n))*r*P ≤ c*(r*V) := by
  apply pay_with_log _ r0 B0 volume sumBound credit
  rw [←height2_log]
  exact mul_pos ((by norm_num : (0:ℝ)<1000).trans_le height) (log_pos (by norm_num))

def endpointCharge (unchecked checked : ℝ) : ℝ := 22.807*unchecked+0.046015*checked

/-- The comparison fee grows at most cubically and the volume
normalization linearly. Both exponential rates cover that growth. -/
theorem normalized {n : ℕ} (height : 1000 ≤ height2 n) {u c : ℝ}
    (u0 : 0 ≤ u) (c0 : 0 ≤ c) :
    ((31/250:ℝ)/0.56)*logReference n*fee n*budget (height2 n) u c ≤ endpointCharge u c := by
  let h := height2 n
  let y := h/1000
  let W : ℝ := (31/250)/0.56*693.147181*(1.644*5.441*11.882^2)
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ) ≤ 1000).trans height
  have y0 : 0 ≤ y := by unfold y; positivity
  have Vnorm : ((31/250:ℝ)/0.56)*logReference n*fee n ≤ W*y^4 := by
    have logCap : logReference n ≤ 693.147181*y := by
      rw [←height2_log]
      change h*log 2 ≤ 693.147181*y
      have q := mul_le_mul_of_nonneg_left log_two_lt_d9.le h0
      unfold y
      linarith only [q,h0]
    calc
      _ ≤ ((31/250:ℝ)/0.56)*(693.147181*y)*((1.644*5.441*11.882^2)*y^3) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left logCap (by norm_num))
          (fee_growth height) (fee_nonneg n) (by positivity)
      _ = _ := by unfold W; ring
  have uDy : y^4*dyad (-0.019375*h) ≤ dyad (-0.019375*1000) :=
    FeeWeightedInverse.anchored (by norm_num) height 4 (by norm_num; linarith only [log_two_gt_d9])
  have cDy : y^4*dyad (-(17/600)*h) ≤ dyad (-(17/600)*1000) :=
    FeeWeightedInverse.anchored (by norm_num) height 4 (by norm_num; linarith only [log_two_gt_d9])
  have uDy0 : dyad (-0.019375*1000) ≤ 1.47081e-6 :=
    dyad_bound (-19.375) 1.47081e-6 (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have cDy0 : dyad (-(17/600)*1000) ≤ 2.957e-9 :=
    by
      rw [show -(17/600:ℝ)*1000 = -(85/3) by norm_num]
      exact dyad_bound (-(85/3)) 2.957e-9 (by norm_num)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have B0 : 0 ≤ budget h u c := by unfold budget; positivity [dyad_pos (-0.019375*h),dyad_pos (-(17/600)*h)]
  have uCost : W*80*(y^4*dyad (-0.019375*h)) ≤ 22.807 :=
    (mul_le_mul_of_nonneg_left (uDy.trans uDy0) (by unfold W; positivity)).trans
      (by unfold W; norm_num)
  have cCost : W*80*(y^4*dyad (-(17/600)*h)) ≤ 0.046015 :=
    (mul_le_mul_of_nonneg_left (cDy.trans cDy0) (by unfold W; positivity)).trans
      (by unfold W; norm_num)
  calc
    _ ≤ W*y^4*budget h u c := mul_le_mul_of_nonneg_right Vnorm B0
    _ = (W*80*(y^4*dyad (-0.019375*h)))*u+(W*80*(y^4*dyad (-(17/600)*h)))*c := by unfold budget; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right uCost u0) (mul_le_mul_of_nonneg_right cCost c0)

theorem paid_from_moments {n : ℕ} {r V P cap u c : ℝ} (height : 1000 ≤ height2 n)
    (r0 : 0 ≤ r) (volume : 0.56 ≤ V*((31/250:ℝ)*logReference n)) (u0 : 0 ≤ u) (c0 : 0 ≤ c)
    (T : Finset Cell) (wU wC : Cell → ℝ)
    (momentU : (∑ x∈T,wU x*dyad ((x.1:ℝ)/2+x.2)) ≤ dyad (0.355625*height2 n)*u)
    (momentC : (∑ x∈T,wC x*dyad ((x.1:ℝ)/2+x.2)) ≤ dyad ((26/75)*height2 n)*c)
    (raw : P ≤ 1.644*80*((∑ x∈T,wU x*positiveDyad (height2 n) x)+
      ∑ x∈T,wC x*positiveDyad (height2 n) x))
    (endpoint : endpointCharge u c ≤ cap) :
    tailFee 1 (comparisonCost (comparisonAddressSize n))*r*P ≤ cap*(r*V) := by
  let h := height2 n
  have b0 : 0 ≤ budget h u c := by unfold budget; positivity [dyad_pos (-0.019375*h),dyad_pos (-(17/600)*h)]
  apply pay_with height r0 b0 volume _ ((normalized height u0 c0).trans endpoint)
  have useU := mul_le_mul_of_nonneg_left momentU (dyad_pos (-(3/8:ℝ)*h)).le
  have useC := mul_le_mul_of_nonneg_left momentC (dyad_pos (-(3/8:ℝ)*h)).le
  have ufit : (∑ x∈T,wU x*positiveDyad h x) ≤ u*dyad (-0.019375*h) := by
    rw [read_moment]
    refine useU.trans_eq ?_
    rw [←mul_assoc,←dyad_add,mul_comm]
    congr 2
    ring
  have cfit : (∑ x∈T,wC x*positiveDyad h x) ≤ c*dyad (-(17/600)*h) := by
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
end OppermannP2.JointPivotEndpoint1000
