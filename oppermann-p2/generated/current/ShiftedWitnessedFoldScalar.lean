import ShiftedWitnessedFoldPaid
import ShiftedIdentityScalar
import FeeWeightedInverse

/-! A single ray payment for the witnessed nonidentity folds. Each exact
dyadic decay absorbs the polynomial growth of the same term. -/

namespace OppermannP2.ShiftedWitnessedFoldScalar

open Finset Real
open TentTailCount (logReference reference cutoff)
open EulerScoreLaw (law delta)
open ScoreSievePhysicalAxes (ordinarySet)
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open ScoreSieveShiftedMass (triangularMean shiftWidth)
open ShiftedTailTransport (comparisonAddressSize Cuts)
open ShiftedWitnessedFoldMoments
open ShiftedWitnessedFoldPaid (contribution witnessed_folded_on_ray)
open OccupiedSupport (boxesAt)
open ScoreSieveWordMasks (comparisonCost)
open ShiftedFoldPaid (foldedFee)
open ShiftedFoldAggregate (diagonalMultiplier positiveMultiplier inverseMultiplier)
open TailHeight (height2 height2_log)
open HeadTailAddresses (addressSize)
open PrefixCrossedMomentsAudit (dyad G)
open ShiftedFoldMoments (G_half G_quarter G_five_quarters G_three_halves)
open private dyad_pos dyad_add G_pos from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private radius_D radius_P from ShiftedIdentityScalar
open private folded_log_width from ShiftedFoldMoments
open private log_fee_anchor exp_upper dyad_bound from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit
open scoped Classical

noncomputable section

private theorem address_fee {n : ℕ} (height : 1230 ≤ height2 n) :
    let J := comparisonCost (comparisonAddressSize n)
    0 ≤ foldedFee J ∧ foldedFee J ≤ 217*(height2 n/1230)^2 := by
  intro J
  let y := height2 n/1230
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ)<1230)).mpr height
  have y0 : 0 ≤ y := zero_le_one.trans y1
  have yPos : 0 < y := zero_lt_one.trans_le y1
  have s : logReference n = (1230*log 2)*y := by
    rw [←height2_log]
    unfold y
    ring
  have hw : (1230:ℝ)*log 2 ≤ 1000 := by linarith only [Real.log_two_lt_d9]
  have size : comparisonAddressSize n ≤ (1104*1000+4)*y := by
    unfold comparisonAddressSize addressSize
    apply max_le
    · rw [s]
      have q := mul_le_mul_of_nonneg_right hw y0
      nlinarith only [q,y1]
    · linarith only [y1]
  have lower : (1:ℝ) ≤ comparisonAddressSize n :=
    (by norm_num : (1:ℝ) ≤ 1000000).trans (le_max_right _ _)
  have lg := log_le_log (zero_lt_one.trans_le lower) size
  rw [log_mul (by norm_num : (1104*1000+4:ℝ)≠0) yPos.ne'] at lg
  have grow : J ≤ 5.49*y := by
    unfold J comparisonCost
    have lnBound := lg.trans (add_le_add log_fee_anchor (log_le_sub_one_of_pos yPos))
    linarith only [lnBound,y1]
  have J0 : 0 ≤ J := by unfold J comparisonCost; positivity [log_nonneg lower]
  have inner : 2*J+1 ≤ 11.98*y := by linarith only [grow,y1]
  refine ⟨by unfold foldedFee; positivity,?_⟩
  unfold foldedFee
  calc
    _ ≤ 3.288*((5.49*y)*(11.98*y)) := by gcongr
    _ = (3.288*5.49*(11.98:ℝ))*y^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg y)

private theorem exp_half_delta : exp (delta/2) ≤ 1.000251 := by
  have h := exp_upper 0.00025 1.000251 (by decide +kernel) (by decide +kernel)
  norm_num [delta] at h ⊢
  exact h

private theorem exp_five_delta : exp ((5/4:ℝ)*delta) ≤ 1.000626 := by
  have h := exp_upper 0.000625 1.000626 (by decide +kernel) (by decide +kernel)
  norm_num [delta] at h ⊢
  exact h

private theorem decayD : dyad (-0.0278*1230) ≤ 0.00000000005089 :=
  dyad_bound (-34.194) 0.00000000005089 (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private theorem decayPL : dyad (-0.038*1230) ≤ 0.00000000000000851 :=
  dyad_bound (-46.74) 0.00000000000000851 (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private theorem decayPH : dyad (-0.0472*1230) ≤ 0.00000000000000000334 :=
  dyad_bound (-58.056) 0.00000000000000000334 (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private theorem decayIL : dyad (-0.028525*1230) ≤ 0.00000000002743 :=
  dyad_bound (-35.08575) 0.00000000002743 (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private theorem decayIH : dyad (-0.060775*1230) ≤ 0.000000000000000000000032 :=
  dyad_bound (-74.75325) 0.000000000000000000000032 (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private def diagonalWidth (h : ℝ) : ℝ := HeadTailDiagonal.plateau 45 0.4949 h (0.55*h)+1+G (3/2)

private def diagonalRoot (h : ℝ) : ℝ :=
  sqrt (8+log 2*((0.55*h+h/2+1)/2-boundary*h+G (1/2)))

private theorem diagonal_geometry {h : ℝ} (height : 1230 ≤ h) :
    diagonalWidth h ≤ 70.647*(h/1230) ∧ diagonalRoot h ≤ 8.913*(h/1230) := by
  let y := h/1230
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ)<1230)).mpr height
  have y0 : 0 ≤ y := zero_le_one.trans y1
  have h0 : (0:ℝ) ≤ h := (by norm_num : (0:ℝ) ≤ 1230).trans height
  have eq : h=1230*y := by unfold y; ring
  constructor
  · have plateau : HeadTailDiagonal.plateau 45 0.4949 h (0.55*h) ≤ 0.05*h+6.6 := by
      unfold HeadTailDiagonal.plateau
      apply max_le (by positivity)
      linarith only [folded_log_width]
    unfold diagonalWidth
    linarith only [plateau,G_three_halves,y1,eq]
  · have line : (0.55*h+h/2+1)/2-boundary*h+G (1/2) ≤ 103.05222*y := by
      unfold boundary
      linarith only [y1,eq,G_half]
    have ll : log 2 ≤ 0.69314719 := by linarith only [Real.log_two_lt_d9]
    have yy : y ≤ y^2 := by nlinarith only [mul_nonneg y0 (sub_nonneg.mpr y1)]
    unfold diagonalRoot
    apply (sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    have bound := (mul_le_mul_of_nonneg_left line (log_nonneg (by norm_num : (1:ℝ)≤2))).trans
      (mul_le_mul_of_nonneg_right ll (show (0:ℝ) ≤ 103.05222*y by positivity))
    change 8+log 2*((0.55*h+h/2+1)/2-boundary*h+G (1/2)) ≤ (8.913*y)^2
    nlinarith only [bound,yy,y1,y0]

private theorem multiplier_growth {h : ℝ} (height : 1230 ≤ h) :
    let y := h/1230
    diagonalMultiplier h ≤ 950*y ∧ positiveMultiplier h ≤ 71456*y ∧ inverseMultiplier h ≤ 52371*y := by
  intro y
  have y0 : 0 ≤ y := div_nonneg ((by norm_num : (0:ℝ)≤1230).trans height) (by norm_num)
  have hl : h*log 2 ≤ (1230*0.69314719)*y := by
    rw [show h=1230*y by unfold y; ring]
    calc
      _ ≤ (1230*y)*0.69314719 :=
        mul_le_mul_of_nonneg_left (by linarith only [Real.log_two_lt_d9]) (by positivity)
      _ = _ := by ring
  have sq2 : sqrt (2:ℝ) ≤ 1.414214 := (sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  refine ⟨?_,?_,?_⟩
  · unfold diagonalMultiplier
    calc
      _ ≤ (6.27/8)*((1230*0.69314719)*y)*1.4215 := by gcongr; exact radius_D
      _ ≤ _ := by nlinarith only [y0]
  · unfold positiveMultiplier
    calc
      _ ≤ (24.6*((1230*0.69314719)*y))*1.414214*2.40910 := by gcongr; exact radius_P
      _ ≤ _ := by nlinarith only [y0]
  · unfold inverseMultiplier
    calc
      _ ≤ (30.4/(0.4949:ℝ))*((1230*0.69314719)*y) := by gcongr
      _ ≤ _ := by nlinarith only [y0]

private theorem large_inverse_exp (n : ℕ) :
    exp (-(5/4:ℝ)*ShiftedFoldStripMoments.edge1230 n) =
      exp ((5/4:ℝ)*delta)*dyad (-0.037875*height2 n) := by
  rw [ShiftedFoldStripMoments.edge1230,←height2_log,dyad,rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    ←exp_add]
  congr 1
  ring

private theorem body_growth {n : ℕ} (height : 1230 ≤ height2 n) :
    let h := height2 n
    let y := h/1230
    body n ≤
      (52640*y^3)*dyad (-0.0278*h)+(64410*y)*dyad (-0.038*h)+
      (329520000*y^2)*dyad (-0.0472*h)+(606*y)*dyad (-0.028525*h)+
      (46640000*y)*dyad (-0.060775*h) := by
  intro h y
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ)<1230)).mpr height
  have y0 : 0 ≤ y := zero_le_one.trans y1
  have heq : h=1230*y := by unfold y; ring
  have extra : 0.0344*h+1 ≤ (0.0344*1230+1)*y := by linarith only [heq,y1]
  obtain ⟨diagCap,posCap,invCap⟩ := multiplier_growth height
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
  let DA := 3.464102*diagonalMultiplier h*0.00744*diagonalWidth h*G (1/2)*diagonalRoot h
  let PA := 10.392306*positiveMultiplier h*G (1/2)
  let IA := 41.03246*inverseMultiplier h*G (5/4)*G (1/4)
  have d : DA ≤ 52640*y^3 := by
    unfold DA
    calc
      _ ≤ 3.464102*(950*y)*0.00744*(70.647*y)*3.41422*(8.913*y) := by gcongr
      _ ≤ _ := by nlinarith only [pow_nonneg y0 3]
  have pL : PA*(0.00744*G (1/2)) ≤ 64410*y := by
    unfold PA
    calc
      _ ≤ 10.392306*(71456*y)*3.41422*(0.00744*3.41422) := by
        gcongr
      _ ≤ _ := by nlinarith only [y0]
  have pH : PA*(3*exp (delta/2))*(0.0344*h+1) ≤ 329520000*y^2 := by
    unfold PA
    calc
      _ ≤ 10.392306*(71456*y)*3.41422*(3*1.000251)*((0.0344*1230+1)*y) := by
        gcongr
        exact exp_half_delta
      _ ≤ _ := by nlinarith only [sq_nonneg y]
  have iL : IA*0.000026 ≤ 606*y := by
    unfold IA
    calc
      _ ≤ 41.03246*(52371*y)*1.72548*6.2853*0.000026 := by gcongr
      _ ≤ _ := by nlinarith only [y0]
  have iH : IA*(2*exp ((5/4:ℝ)*delta)) ≤ 46640000*y := by
    unfold IA
    calc
      _ ≤ 41.03246*(52371*y)*1.72548*6.2853*(2*1.000626) := by
        gcongr
        exact exp_five_delta
      _ ≤ _ := by nlinarith only [y0]
  have eq : body n = DA*dyad (-0.0278*h)+PA*(0.00744*G (1/2))*dyad (-0.038*h)+
      PA*(3*exp (delta/2))*(0.0344*h+1)*dyad (-0.0472*h)+IA*0.000026*dyad (-0.028525*h)+
      IA*(2*exp ((5/4:ℝ)*delta))*dyad (-0.060775*h) := by
    unfold body diagonalCap positiveCap inverseCap diagonalCapOfMass positiveCapOfMass inverseCapOfMass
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

private theorem attach {h : ℝ} (height : 1230 ≤ h) (k : ℕ) {rate cap : ℝ}
    (slope : (k:ℝ)/1230+log 2*rate ≤ 0) (decay : dyad (rate*1230) ≤ cap) :
    (h/1230)^k*dyad (rate*h) ≤ cap :=
  (FeeWeightedInverse.anchored (by norm_num : (0:ℝ)<1230) height k slope).trans decay

set_option maxHeartbeats 600000 in
theorem normalized_fee {n : ℕ} (height : 1230 ≤ height2 n) :
    (31/250:ℝ)/0.56*foldedFee (comparisonCost (comparisonAddressSize n))*body n ≤ 0.00013 := by
  let h := height2 n
  let y := h/1230
  let J := comparisonCost (comparisonAddressSize n)
  obtain ⟨fee0,fee⟩ := address_fee height
  have y0 : 0 ≤ y := div_nonneg ((by norm_num : (0:ℝ) ≤ 1230).trans height) (by norm_num)
  have bd := body_growth height
  let B := (52640*y^3)*dyad (-0.0278*h)+(64410*y)*dyad (-0.038*h)+
      (329520000*y^2)*dyad (-0.0472*h)+(606*y)*dyad (-0.028525*h)+
      (46640000*y)*dyad (-0.060775*h)
  have B0 : 0 ≤ B := by
    unfold B
    positivity [dyad_pos (-0.0278*h),dyad_pos (-0.038*h),dyad_pos (-0.0472*h),
      dyad_pos (-0.028525*h),dyad_pos (-0.060775*h)]
  have d := attach height 5 (by linarith only [Real.log_two_gt_d9]) decayD
  have pL := attach height 3 (by linarith only [Real.log_two_gt_d9]) decayPL
  have pH := attach height 4 (by linarith only [Real.log_two_gt_d9]) decayPH
  have iL := attach height 3 (by linarith only [Real.log_two_gt_d9]) decayIL
  have iH := attach height 3 (by linarith only [Real.log_two_gt_d9]) decayIH
  change (31/250:ℝ)/0.56*foldedFee J*body n ≤ _
  calc
    _ ≤ (31/250:ℝ)/0.56*foldedFee J*B := mul_le_mul_of_nonneg_left bd (by positivity)
    _ ≤ (31/250:ℝ)/0.56*(217*y^2)*B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left fee (by positivity)) B0
    _ = (31/250:ℝ)/0.56*217*(52640*(y^5*dyad (-0.0278*h))+
      64410*(y^3*dyad (-0.038*h))+329520000*(y^4*dyad (-0.0472*h))+
      606*(y^3*dyad (-0.028525*h))+46640000*(y^3*dyad (-0.060775*h))) := by unfold B; ring
    _ ≤ (31/250:ℝ)/0.56*217*(52640*0.00000000005089+
      64410*0.00000000000000851+329520000*0.00000000000000000334+
      606*0.00000000002743+46640000*0.000000000000000000000032) := by gcongr
    _ ≤ _ := by norm_num

/-- The shifted nonidentity part on the actual witnessed columns uses
at most .00013 of the common `(r/L)*.56/(31/250)` normalization. -/
theorem witnessed_folded_fee_at1230 {n A B : ℕ} {terminal : ℕ → ℤ} {includeEmpty : Bool}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (height : 1230 ≤ height2 n) (large : 3 ≤ cutoff n) (xp : 0 < reference n)
    (choices : ∀ q∈ordinarySet (reference n),∃ w>0,(terminal q,w)∈law q)
    (radius : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ))
    (T : Finset Cell) (covered : T⊆boxesAt n 0 boundary terminal)
    (chart : Cell → ℕ → Cuts n includeEmpty) :
    let W := shiftWidth (logReference n)
    (∑ k∈T,|triangularMean W (fun s => contribution n A B s terminal k (chart k s))|) ≤
      ((halfRadius (B-A):ℝ)/logReference n)*(0.00013*0.56/(31/250)) := by
  intro W
  have log0 := log_nonneg (by norm_num : (1:ℝ)≤2)
  have L := mul_le_mul_of_nonneg_right height log0
  rw [height2_log] at L
  have at846 : 846 ≤ logReference n := by linarith only [L,Real.log_two_gt_d9]
  have b := normalized_fee height
  have raw := witnessed_folded_on_ray theta hn ha hab hb wide at846 large xp choices radius T covered chart
  apply raw.trans
  have q : (0:ℝ) < (31/250)/0.56 := by norm_num
  have target := (le_div_iff₀ q).mpr (show
    foldedFee (comparisonCost (comparisonAddressSize n))*body n*((31/250:ℝ)/0.56) ≤ 0.00013 by
    rw [mul_comm,←mul_assoc]
    exact b)
  exact mul_le_mul_of_nonneg_left (target.trans_eq (by norm_num)) (by positivity)

#print axioms normalized_fee
#print axioms witnessed_folded_fee_at1230

end
end OppermannP2.ShiftedWitnessedFoldScalar
