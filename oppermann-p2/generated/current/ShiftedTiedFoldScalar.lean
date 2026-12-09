import ShiftedWitnessedFoldScalar
import ShiftedAddressesFromVolume

/-! Anchor the five folded-moment decays using the smaller tied-prime masses. -/

namespace OppermannP2.ShiftedTiedFoldScalar

open Real
open TentTailCount (logReference)
open TailHeight (height2 height2_log)
open ScoreSieveWordMasks (comparisonCost)
open ShiftedTailTransport (comparisonAddressSize)
open ShiftedFoldPaid (foldedFee)
open ShiftedFoldAggregate (diagonalMultiplier positiveMultiplier inverseMultiplier)
open ShiftedWitnessedFoldMoments (boundary bodyOfMass diagonalCapOfMass positiveCapOfMass inverseCapOfMass)
open EulerScoreLaw (delta)
open PrefixCrossedMomentsAudit (dyad G)
open ShiftedFoldMoments (G_half G_quarter G_five_quarters G_three_halves)
open private dyad_pos G_pos from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private dyad_add from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private folded_log_width from ShiftedFoldMoments
open private diagonalWidth diagonalRoot multiplier_growth exp_half_delta exp_five_delta large_inverse_exp
  from ShiftedWitnessedFoldScalar
open private dyad_bound from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit

noncomputable section

abbrev mass32 : ℝ := 2*0.001508267/(2-0.001508267)
abbrev mass94 : ℝ := 2*0.00000056581/(2-0.00000056581)

private theorem address_fee {n : ℕ} (height : 1077 ≤ height2 n) :
    let J := comparisonCost (comparisonAddressSize n)
    0 ≤ foldedFee J ∧ foldedFee J ≤ 213*(height2 n/1077)^2 := by
  intro J
  let y := height2 n/1077
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ)<1077)).mpr height
  have yp : 0 < y := zero_lt_one.trans_le y1
  have anchor : 0 < (1077:ℝ)*log 2 := by positivity
  have floor : (1077:ℝ)*log 2 ≤ logReference n := by
    rw [←height2_log]
    exact mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num))
  have size : (1104:ℝ)*(1077*log 2)+4 ≤ 1000000 := by
    linarith only [Real.log_two_lt_d9]
  have bound := ShiftedAddresses.padded_cost_growth anchor floor size
  have scale : logReference n/(1077*log 2)=y := by
    rw [←height2_log]
    unfold y
    field_simp [ne_of_gt (log_pos (by norm_num : (1:ℝ)<2))]
  have domain : ShiftedAddresses.paddedSize n = comparisonAddressSize n := by
    unfold ShiftedAddresses.paddedSize comparisonAddressSize
    exact max_comm _ _
  rw [domain,scale] at bound
  have lower : (1:ℝ) ≤ comparisonAddressSize n :=
    (by norm_num : (1:ℝ) ≤ 1000000).trans (le_max_right _ _)
  have J0 : 0 ≤ J := by unfold J comparisonCost; positivity [log_nonneg lower]
  have inner : 2*J+1 ≤ 11.882*y := by linarith only [bound,y1]
  refine ⟨by unfold foldedFee; positivity,?_⟩
  unfold foldedFee
  calc
    _ ≤ 3.288*((5.441*y)*(11.882*y)) := by gcongr
    _ = (3.288*5.441*(11.882:ℝ))*y^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg y)

private theorem diagonal_geometry {h : ℝ} (height : 1077 ≤ h) :
    diagonalWidth h ≤ 63*(h/1077) ∧ diagonalRoot h ≤ 8.42*(h/1077) := by
  let y := h/1077
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ)<1077)).mpr height
  have y0 : 0 ≤ y := zero_le_one.trans y1
  have eq : h=1077*y := by unfold y; ring
  constructor
  · have plateau : HeadTailDiagonal.plateau 45 0.4949 h (0.55*h) ≤ 0.05*h+6.6 := by
      unfold HeadTailDiagonal.plateau
      apply max_le (by positivity)
      linarith only [folded_log_width]
    unfold diagonalWidth
    linarith only [plateau,G_three_halves,y1,eq]
  · have line : (0.55*h+h/2+1)/2-boundary*h+G (1/2) ≤ 90.72042*y := by
      unfold boundary
      linarith only [y1,eq,G_half]
    have ll : log 2 ≤ 0.69314719 := by linarith only [Real.log_two_lt_d9]
    have yy : y ≤ y^2 := by nlinarith only [mul_nonneg y0 (sub_nonneg.mpr y1)]
    unfold diagonalRoot
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have bound := (mul_le_mul_of_nonneg_left line (log_nonneg (by norm_num : (1:ℝ)≤2))).trans
      (mul_le_mul_of_nonneg_right ll (show (0:ℝ) ≤ 90.72042*y by positivity))
    change 8+log 2*((0.55*h+h/2+1)/2-boundary*h+G (1/2)) ≤ (8.42*y)^2
    nlinarith only [bound,yy,y1,y0]

private theorem multiplier_growth1077 {h : ℝ} (height : 1077 ≤ h) :
    let y := h/1077
    diagonalMultiplier h ≤ 832*y ∧ positiveMultiplier h ≤ 62568*y ∧ inverseMultiplier h ≤ 45857*y := by
  intro y
  have y0 : 0 ≤ y := div_nonneg ((by norm_num : (0:ℝ)≤1077).trans height) (by norm_num)
  have heq : h=1077*y := by unfold y; ring
  have initial : diagonalMultiplier 1230 ≤ 950 ∧ positiveMultiplier 1230 ≤ 71456 ∧
      inverseMultiplier 1230 ≤ 52371 := by
    simpa only [div_self (by norm_num : (1230:ℝ) ≠ 0),mul_one] using multiplier_growth (h:=1230) le_rfl
  obtain ⟨D,P,I⟩ := initial
  have ratio : 0 ≤ (1077:ℝ)/1230*y := by positivity
  refine ⟨?_,?_,?_⟩
  · calc
      _ = diagonalMultiplier 1230*((1077:ℝ)/1230*y) := by unfold diagonalMultiplier; rw [heq]; ring
      _ ≤ 950*((1077:ℝ)/1230*y) := mul_le_mul_of_nonneg_right D ratio
      _ ≤ _ := by nlinarith only [y0]
  · calc
      _ = positiveMultiplier 1230*((1077:ℝ)/1230*y) := by unfold positiveMultiplier; rw [heq]; ring
      _ ≤ 71456*((1077:ℝ)/1230*y) := mul_le_mul_of_nonneg_right P ratio
      _ ≤ _ := by nlinarith only [y0]
  · calc
      _ = inverseMultiplier 1230*((1077:ℝ)/1230*y) := by unfold inverseMultiplier; rw [heq]; ring
      _ ≤ 52371*((1077:ℝ)/1230*y) := mul_le_mul_of_nonneg_right I ratio
      _ ≤ _ := by nlinarith only [y0]

private theorem decayD : dyad (-0.0278*1077) ≤ 9.73e-10 :=
  dyad_bound (-29.9406) 9.73e-10 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem decayPL : dyad (-0.038*1077) ≤ 4.81e-13 :=
  dyad_bound (-40.926) 4.81e-13 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem decayPH : dyad (-0.0472*1077) ≤ 5.01e-16 :=
  dyad_bound (-50.8344) 5.01e-16 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem decayIL : dyad (-0.028525*1077) ≤ 5.66e-10 :=
  dyad_bound (-30.721425) 5.66e-10 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem decayIH : dyad (-0.060775*1077) ≤ 1.99e-20 :=
  dyad_bound (-65.454675) 1.99e-20 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def majorant (h : ℝ) : ℝ :=
  let y := h/1077
  (7880*y^3)*dyad (-0.0278*h)+(11442*y)*dyad (-0.038*h)+
    (253471000*y^2)*dyad (-0.0472*h)+(12*y)*dyad (-0.028525*h)+
    (40839000*y)*dyad (-0.060775*h)

private theorem body_growth {n : ℕ} (height : 1077 ≤ height2 n) :
    bodyOfMass n mass32 mass94 ≤ majorant (height2 n) := by
  let h := height2 n
  let y := h/1077
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ)<1077)).mpr height
  have y0 : 0 ≤ y := zero_le_one.trans y1
  have heq : h=1077*y := by unfold y; ring
  have extra : 0.0344*h+1 ≤ (0.0344*1077+1)*y := by linarith only [heq,y1]
  obtain ⟨diagCap,posCap,invCap⟩ := multiplier_growth1077 height
  obtain ⟨wide,root⟩ := diagonal_geometry height
  have gc : 0 ≤ G (1/2) := (G_pos (by norm_num)).le
  have gq : 0 ≤ G (1/4) := (G_pos (by norm_num)).le
  have gf : 0 ≤ G (5/4) := (G_pos (by norm_num)).le
  have gcCap := G_half
  have gqCap := G_quarter
  have gfCap := G_five_quarters
  have diag0 : 0 ≤ diagonalWidth h :=
    add_nonneg (add_nonneg (le_max_left _ _) zero_le_one) (G_pos (s:=3/2) (by norm_num)).le
  have root0 : 0 ≤ diagonalRoot h := sqrt_nonneg _
  have m32 : mass32 ≤ 0.00150941 := by norm_num [mass32]
  have m94 : mass94 ≤ 0.000000565811 := by norm_num [mass94]
  have m320 : 0 ≤ mass32 := by norm_num [mass32]
  have m940 : 0 ≤ mass94 := by norm_num [mass94]
  let DA := 3.464102*diagonalMultiplier h*mass32*diagonalWidth h*G (1/2)*diagonalRoot h
  let PA := 10.392306*positiveMultiplier h*G (1/2)
  let IA := 41.03246*inverseMultiplier h*G (5/4)*G (1/4)
  have d : DA ≤ 7880*y^3 := by
    unfold DA
    calc
      _ ≤ 3.464102*(832*y)*0.00150941*(63*y)*3.41422*(8.42*y) := by gcongr
      _ ≤ _ := by nlinarith only [pow_nonneg y0 3]
  have pL : PA*(mass32*G (1/2)) ≤ 11442*y := by
    unfold PA
    calc
      _ ≤ 10.392306*(62568*y)*3.41422*(0.00150941*3.41422) := by gcongr
      _ ≤ _ := by nlinarith only [y0]
  have pH : PA*(3*exp (delta/2))*(0.0344*h+1) ≤ 253471000*y^2 := by
    unfold PA
    calc
      _ ≤ 10.392306*(62568*y)*3.41422*(3*1.000251)*((0.0344*1077+1)*y) := by
        gcongr
        exact exp_half_delta
      _ ≤ _ := by nlinarith only [sq_nonneg y]
  have iL : IA*mass94 ≤ 12*y := by
    unfold IA
    calc
      _ ≤ 41.03246*(45857*y)*1.72548*6.2853*0.000000565811 := by gcongr
      _ ≤ _ := by nlinarith only [y0]
  have iH : IA*(2*exp ((5/4:ℝ)*delta)) ≤ 40839000*y := by
    unfold IA
    calc
      _ ≤ 41.03246*(45857*y)*1.72548*6.2853*(2*1.000626) := by
        gcongr
        exact exp_five_delta
      _ ≤ _ := by nlinarith only [y0]
  have eq : bodyOfMass n mass32 mass94 = DA*dyad (-0.0278*h)+PA*(mass32*G (1/2))*dyad (-0.038*h)+
      PA*(3*exp (delta/2))*(0.0344*h+1)*dyad (-0.0472*h)+IA*mass94*dyad (-0.028525*h)+
      IA*(2*exp ((5/4:ℝ)*delta))*dyad (-0.060775*h) := by
    unfold bodyOfMass diagonalCapOfMass positiveCapOfMass inverseCapOfMass
    rw [large_inverse_exp]
    simp only [DA,PA,IA,diagonalWidth,diagonalRoot,h]
    rw [show -0.0278*height2 n = -(height2 n)/4+boundary*height2 n/2 by unfold boundary; ring,
      show -0.038*height2 n = -3*height2 n/8+0.275*height2 n+0.062*height2 n by ring,
      show -0.0472*height2 n = -3*height2 n/8+0.275*height2 n+0.0528*height2 n by ring,
      show -0.028525*height2 n = -3*height2 n/4+0.7271*height2 n+-0.005625*height2 n by ring,
      show -0.060775*height2 n = -3*height2 n/4+0.7271*height2 n+-0.037875*height2 n by ring]
    simp only [dyad_add]
    ring
  rw [eq]
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right d (dyad_pos _).le) (mul_le_mul_of_nonneg_right pL (dyad_pos _).le))
    (mul_le_mul_of_nonneg_right pH (dyad_pos _).le)) (mul_le_mul_of_nonneg_right iL (dyad_pos _).le))
    (mul_le_mul_of_nonneg_right iH (dyad_pos _).le)

private theorem attach {h : ℝ} (height : 1077 ≤ h) (k : ℕ) {rate cap : ℝ}
    (slope : (k:ℝ)/1077+log 2*rate ≤ 0) (decay : dyad (rate*1077) ≤ cap) :
    (h/1077)^k*dyad (rate*h) ≤ cap :=
  (FeeWeightedInverse.anchored (by norm_num : (0:ℝ)<1077) height k slope).trans decay

set_option maxHeartbeats 600000 in
theorem normalized_fee {n : ℕ} (height : 1077 ≤ height2 n) :
    (31/250:ℝ)/0.56*foldedFee (comparisonCost (comparisonAddressSize n))*bodyOfMass n mass32 mass94 ≤ 0.000369 := by
  let h := height2 n
  let y := h/1077
  let J := comparisonCost (comparisonAddressSize n)
  obtain ⟨fee0,fee⟩ := address_fee height
  have y0 : 0 ≤ y := div_nonneg ((by norm_num : (0:ℝ) ≤ 1077).trans height) (by norm_num)
  have B0 : 0 ≤ majorant h := by
    unfold majorant
    positivity [dyad_pos (-0.0278*h),dyad_pos (-0.038*h),dyad_pos (-0.0472*h),
      dyad_pos (-0.028525*h),dyad_pos (-0.060775*h)]
  have d := attach height 5 (by linarith only [Real.log_two_gt_d9]) decayD
  have pL := attach height 3 (by linarith only [Real.log_two_gt_d9]) decayPL
  have pH := attach height 4 (by linarith only [Real.log_two_gt_d9]) decayPH
  have iL := attach height 3 (by linarith only [Real.log_two_gt_d9]) decayIL
  have iH := attach height 3 (by linarith only [Real.log_two_gt_d9]) decayIH
  change (31/250:ℝ)/0.56*foldedFee J*bodyOfMass n mass32 mass94 ≤ _
  calc
    _ ≤ (31/250:ℝ)/0.56*foldedFee J*majorant h := mul_le_mul_of_nonneg_left (body_growth height) (by positivity)
    _ ≤ (31/250:ℝ)/0.56*(213*y^2)*majorant h :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left fee (by positivity)) B0
    _ = (31/250:ℝ)/0.56*213*(7880*(y^5*dyad (-0.0278*h))+
      11442*(y^3*dyad (-0.038*h))+253471000*(y^4*dyad (-0.0472*h))+
      12*(y^3*dyad (-0.028525*h))+40839000*(y^3*dyad (-0.060775*h))) := by unfold majorant y; ring
    _ ≤ (31/250:ℝ)/0.56*213*(7880*9.73e-10+
      11442*4.81e-13+253471000*5.01e-16+12*5.66e-10+40839000*1.99e-20) := by gcongr
    _ ≤ _ := by norm_num

#print axioms normalized_fee

end
end OppermannP2.ShiftedTiedFoldScalar
