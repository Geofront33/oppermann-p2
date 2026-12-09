import ShiftedSingletonRay1230
import ShiftedWitnessedFoldScalar

/-! The singleton short row uses the same occupied area bound as the
tail, with the short coordinate capped by the ordinary prime cutoff. -/

namespace OppermannP2.ShiftedSingletonScalar1230

open Finset Real
open TentTailCount (reference logReference cutoff)
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open ScoreSievePhysicalAxes (ordinarySet mem_ordinarySet)
open EulerScoreLaw (law)
open ScoreSieveShiftedMass (triangularMean shiftWidth mean_const)
open ScoreSieveWordMasks (comparisonCost)
open HeadTailAddresses (addressSize)
open ShiftedTailTransport (comparisonAddressSize)
open ShiftedIdentityTensor (boxPrice diagonalPrice positivePrice)
open ShiftedIdentityMoments (diagonalFactor positiveFactor diagonalMoment positiveMoment diagonal_le positive_le)
open ShiftedFoldAggregate (diagonalMultiplier positiveMultiplier)
open ShiftedSingletonRay1230 (head_price_point density)
open ShiftedSingletonTensor1230 (head_row_valid)
open ShiftedLowSplit1230 (headContribution headShortCoordinates head_short_word)
open ShiftedExceptional1230 (boundary)
open OccupiedSupport (boxesAt)
open PrefixCrossedMomentsAudit (dyad G)
open ShiftedFoldMoments (G_half G_quarter)
open TailHeight (height2 height2_log)
open private abs_mean_le from ShiftedFoldPaid
open private diagonalWidth diagonalRoot diagonal_geometry multiplier_growth decayD decayPL
  from ShiftedWitnessedFoldScalar
open private dyad_pos G_pos dyad_add dyad_order cast_axis
  from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private log_fee_anchor from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit
open private half_coefficient geometric_threeQuarters from FeeWeightedInverse
open scoped Classical

noncomputable section

abbrev headFee (n : ℕ) : ℝ := 0.896*(2*comparisonCost (comparisonAddressSize n)+1)

private theorem fee_envelope {n : ℕ} (height : 1230 ≤ height2 n) :
    0 ≤ headFee n ∧ headFee n ≤ 10.735*(height2 n/1230) := by
  let y := height2 n/1230
  let J := comparisonCost (comparisonAddressSize n)
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ)<1230)).mpr height
  have eq : logReference n = (1230*log 2)*y := by
    rw [←height2_log]; unfold y; ring
  have addr : comparisonAddressSize n ≤ (1104*1000+4)*y := by
    unfold comparisonAddressSize addressSize
    apply max_le
    · rw [eq]
      have v := mul_le_mul_of_nonneg_right
        (show (1230:ℝ)*log 2 ≤ 1000 by linarith only [log_two_lt_d9]) (zero_le_one.trans y1)
      linarith only [v,y1]
    · linarith only [y1]
  have lo : (1:ℝ) ≤ comparisonAddressSize n := (by norm_num : (1:ℝ) ≤ 1000000).trans (le_max_right _ _)
  have yp := zero_lt_one.trans_le y1
  have lg := log_le_log (zero_lt_one.trans_le lo) addr
  rw [log_mul (by norm_num : (1104*1000+4:ℝ)≠0) yp.ne'] at lg
  have b := lg.trans (add_le_add log_fee_anchor (log_le_sub_one_of_pos yp))
  have J0 : 0 ≤ J := by unfold J comparisonCost; positivity [log_nonneg lo]
  have Jcap : J ≤ 5.49*y := by unfold J comparisonCost; linarith only [b,y1]
  change 0 ≤ 0.896*(2*J+1) ∧ 0.896*(2*J+1) ≤ 10.735*y
  exact ⟨by positivity,by linarith only [Jcap,y1]⟩

private theorem decay_integer {h : ℝ} {m : ℕ} (atAnchor : h ≤ -(m:ℝ)) :
    dyad h ≤ 1/(2:ℝ)^m := by
  apply (dyad_order atAnchor).trans_eq
  unfold dyad
  rw [rpow_neg (by norm_num : (0:ℝ)≤2),rpow_natCast,one_div]

private theorem decay {h a cap : ℝ} (height : 1230 ≤ h) (k : ℕ)
    (slope : (k:ℝ)/1230+log 2*a ≤ 0) (value : dyad (a*1230) ≤ cap) :
    (h/1230)^k*dyad (a*h) ≤ cap :=
  (FeeWeightedInverse.anchored (by norm_num : (0:ℝ)<1230) height k slope).trans value

private theorem diagonal_moment {h r : ℝ} (height : 1230 ≤ h)
    (rad : 0.4949*dyad (h/2) ≤ r) (T : Finset Cell)
    (area : ∀ k∈T,(k.1:ℝ)+k.2 ≤ 0.55*h)
    (long : ∀ k∈T,(k.1:ℝ) ≤ boundary*h) :
    (∑ k∈T,diagonalMoment r k) ≤ diagonalWidth h*dyad (boundary*h/2)*G (1/2)*diagonalRoot h := by
  have h0 : (0:ℝ) ≤ h := (by norm_num : (0:ℝ) ≤ 1230).trans height
  have raw := HeadTailDiagonal.sum_diagonal_jensen T (t:=3/2) (c:=11/5) (lam:=0.4949)
    (area:=0.55*h) (long:=boundary*h) (C:=8) (l:=log 2)
    (by norm_num) (by norm_num) (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_right (by norm_num [boundary]) h0)
    ((mul_le_mul_of_nonneg_right (by norm_num [boundary] : boundary ≤ 1/2) h0).trans_eq (by ring))
    (by norm_num) (log_nonneg (by norm_num)) rad area long
  have plateau : HeadTailDiagonal.plateau (11/5) 0.4949 h (0.55*h) ≤
      HeadTailDiagonal.plateau 45 0.4949 h (0.55*h) := by
    unfold HeadTailDiagonal.plateau
    apply max_le_max le_rfl
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (log_le_log (by norm_num) (by norm_num))
      (log_nonneg (by norm_num)))
  refine (show (∑ k∈T,diagonalMoment r k) ≤ _ from raw).trans ?_
  unfold diagonalWidth diagonalRoot
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add (add_le_add plateau le_rfl) le_rfl) (dyad_pos _).le)
      (G_pos (by norm_num)).le) (sqrt_nonneg _)

private theorem diagonal_envelope {h r : ℝ} (height : 1230 ≤ h)
    (rad : 0.4949*dyad (h/2) ≤ r) (T : Finset Cell)
    (area : ∀ k∈T,(k.1:ℝ)+k.2 ≤ 0.55*h)
    (long : ∀ k∈T,(k.1:ℝ) ≤ boundary*h) :
    (h*log 2)*(∑ k∈T,diagonalPrice (2^k.1) (2^k.2) r) ≤
      (2042500*(h/1230)^3)*dyad (-0.0278*h) := by
  let y := h/1230
  have h0 : (0:ℝ) ≤ h := (by norm_num : (0:ℝ) ≤ 1230).trans height
  have y0 : 0 ≤ y := div_nonneg h0 (by norm_num)
  have d0 : 0 ≤ diagonalMultiplier h := by unfold diagonalMultiplier; positivity
  have z0 : 0 ≤ diagonalFactor 0.4949 h := by unfold diagonalFactor; positivity [dyad_pos (-h/4)]
  have wide0 : 0 ≤ diagonalWidth h := add_nonneg
    (add_nonneg (le_max_left _ _) zero_le_one) (G_pos (s:=3/2) (by norm_num)).le
  have root0 : 0 ≤ diagonalRoot h := sqrt_nonneg _
  have gh := G_half
  have gg : 0 ≤ G (1/2) := (G_pos (by norm_num)).le
  obtain ⟨widthCap,root⟩ := diagonal_geometry height
  have c := (multiplier_growth height).1
  have coef : diagonalMultiplier h*diagonalWidth h*G (1/2)*diagonalRoot h ≤ 2042500*y^3 := by
    calc
      _ ≤ (950*y)*(70.647*y)*3.41422*(8.913*y) := by gcongr
      _ ≤ _ := by nlinarith only [pow_nonneg y0 3]
  have m := diagonal_moment height rad T area long
  have p := sum_le_sum (fun k (_ : k∈T) => diagonal_le k (by norm_num) rad)
  rw [←mul_sum] at p
  calc
    _ ≤ (h*log 2)*(diagonalFactor 0.4949 h*(∑ k∈T,diagonalMoment r k)) :=
      mul_le_mul_of_nonneg_left p (by positivity)
    _ ≤ (h*log 2)*(diagonalFactor 0.4949 h*(diagonalWidth h*
      dyad (boundary*h/2)*G (1/2)*diagonalRoot h)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m z0) (by positivity)
    _ = (diagonalMultiplier h*diagonalWidth h*G (1/2)*diagonalRoot h)*dyad (-0.0278*h) := by
      rw [show -0.0278*h=-h/4+boundary*h/2 by unfold boundary; ring,dyad_add]
      unfold diagonalFactor diagonalMultiplier
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right coef (dyad_pos _).le

private theorem positive_envelope {h r : ℝ} (height : 1230 ≤ h)
    (rad : 0.4949*dyad (h/2) ≤ r) (T : Finset Cell)
    {rho : Cell → ℝ} (rho0 : ∀ k∈T,0 ≤ rho k) (unit : ∀ k∈T,rho k ≤ 1)
    (area : ∀ k∈T,(k.1:ℝ)+k.2 ≤ 0.55*h) (short : ∀ k∈T,(k.2:ℝ) ≤ 0.124*h) :
    (h*log 2)*(∑ k∈T,positivePrice (2^k.1) (2^k.2) (dyad h) r (rho k)) ≤
      (833000*(h/1230))*dyad (-0.038*h) := by
  have h0 : (0:ℝ) ≤ h := (by norm_num : (0:ℝ) ≤ 1230).trans height
  have y0 : 0 ≤ h/1230 := div_nonneg h0 (by norm_num)
  have c := (multiplier_growth height).2.1
  have gh := G_half
  have gg : 0 ≤ G (1/2) := (G_pos (by norm_num)).le
  have m0 : 0 ≤ positiveMultiplier h := by unfold positiveMultiplier; positivity
  have z0 : 0 ≤ positiveFactor 0.4949 h := by unfold positiveFactor; positivity [dyad_pos (-3*h/8)]
  have coef : positiveMultiplier h*G (1/2)*G (1/2) ≤ 833000*(h/1230) := by
    calc
      _ ≤ (71456*(h/1230))*3.41422*3.41422 := by gcongr
      _ ≤ _ := by nlinarith only [y0]
  have raw := ImprovedInverseMoments.mixed_moment (rho:=rho) T (a:=1/2) (t:=1/2)
    (by norm_num) (by norm_num) area short unit
  have bound : (∑ k∈T,positiveMoment (rho k) k) ≤ dyad (0.337*h)*G (1/2)*G (1/2) := by
    simpa only [positiveMoment,show ((1/2:ℝ)+1/2)=1 by norm_num,one_mul,
      show (1/2:ℝ)*(0.55*h)+(1/2:ℝ)*(0.124*h)=0.337*h by ring] using raw
  have p := sum_le_sum (fun k hk => positive_le k (by norm_num) (rho0 k hk) rad)
  rw [←mul_sum] at p
  calc
    _ ≤ (h*log 2)*(positiveFactor 0.4949 h*(∑ k∈T,positiveMoment (rho k) k)) :=
      mul_le_mul_of_nonneg_left p (by positivity)
    _ ≤ (h*log 2)*(positiveFactor 0.4949 h*(dyad (0.337*h)*G (1/2)*G (1/2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound z0) (by positivity)
    _ = (positiveMultiplier h*G (1/2)*G (1/2))*dyad (-0.038*h) := by
      rw [show -0.038*h=-3*h/8+0.337*h by ring,dyad_add]
      unfold positiveFactor positiveMultiplier
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right coef (dyad_pos _).le

private theorem inv_envelope {h r : ℝ} (height : 1230 ≤ h)
    (rad : 0.4949*dyad (h/2) ≤ r) (T : Finset Cell)
    {rho : Cell → ℝ} (rho0 : ∀ k∈T,0 ≤ rho k) (unit : ∀ k∈T,rho k ≤ 1)
    (area : ∀ k∈T,(k.1:ℝ)+k.2 ≤ 0.55*h) (short : ∀ k∈T,(k.2:ℝ) ≤ 0.124*h) :
    (h*log 2)*(∑ k∈T,ImprovedIdentityInverse.normalizedPrice (2^k.1) (2^k.2) (dyad h) r (rho k)) ≤
      (341200*(h/1230))*dyad (-0.0484625*h)+(42000000*(h/1230)^2)*dyad (-0.075*h) := by
  let y := h/1230
  have h0 : (0:ℝ) ≤ h := (by norm_num : (0:ℝ) ≤ 1230).trans height
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ)<1230)).mpr height
  have y0 := zero_le_one.trans y1
  have heq : h=1230*y := by unfold y; ring
  have logcap : h*log 2 ≤ 853*y := by
    rw [heq]
    have c := mul_le_mul_of_nonneg_right (show (1230:ℝ)*log 2 ≤ 853 by linarith only [log_two_lt_d9]) y0
    rwa [mul_right_comm] at c
  have short' (k : Cell) (hk : k∈T) : (k.2:ℝ) ≤ 0.15615*h :=
    (short k hk).trans (mul_le_mul_of_nonneg_right (by norm_num) h0)
  have raw := ImprovedInverseMoments.normalized_sum T h0 (by norm_num) rad rho0 unit area short'
  let c₁ := (2*sqrt 2*6.27/(0.4949:ℝ)^(1/2:ℝ))*G (3/4)*G (1/4)
  let c₂ := (4*15.2/(0.4949:ℝ)^(3/4:ℝ))*G 1
  have w0 : 0 ≤ G (3/4) := (G_pos (by norm_num)).le
  have w1 : 0 ≤ G (1/4) := (G_pos (by norm_num)).le
  have c10 : 0 ≤ c₁ := by unfold c₁; positivity
  have c20 : 0 ≤ c₂ := by unfold c₂; positivity [(G_pos (show (0:ℝ)<1 by norm_num)).le]
  have c1 : c₁ ≤ 400 := by
    unfold c₁
    have b := half_coefficient
    have q := geometric_threeQuarters
    have g := G_quarter
    calc
      _ ≤ (25.3*2.468*6.2853:ℝ) :=
        mul_le_mul (mul_le_mul b q w0 (by norm_num)) g w1 (by positivity)
      _ ≤ _ := by norm_num
  have c2 : c₂ ≤ 250 := by
    have gp : PrefixCrossedMomentsAudit.G 1 = 2 := by
      unfold PrefixCrossedMomentsAudit.G dyad
      rw [rpow_neg (by norm_num : (0:ℝ)≤2),rpow_one]
      norm_num
    have lp : (0.4949:ℝ) ≤ (0.4949:ℝ)^(3/4:ℝ) := by
      conv_lhs => rw [←rpow_one (0.4949:ℝ)]
      exact rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    unfold c₂
    rw [gp]
    calc
      _ ≤ ((4*15.2:ℝ)/0.4949)*2 :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (by norm_num) lp) (by norm_num)
      _ ≤ _ := by norm_num
  have l1 : (h*log 2)*c₁ ≤ 341200*y := by
    calc
      _ ≤ (853*y)*400 := by gcongr
      _ = _ := by ring
  have linear : 0.15615*h+1 ≤ 193.065*y := by linarith only [heq,y1]
  have l2 : (h*log 2)*c₂*(0.15615*h+1) ≤ 42000000*y^2 := by
    calc
      _ ≤ (853*y)*250*(193.065*y) := by gcongr
      _ ≤ _ := by nlinarith only [sq_nonneg y]
  refine (mul_le_mul_of_nonneg_left raw (by positivity)).trans ?_
  unfold ImprovedInverseMoments.halfBudget ImprovedInverseMoments.threeQuartersBudget
  have factor : (h*log 2)*(c₁*dyad (-0.0484625*h)+c₂*(0.15615*h+1)*dyad (-0.075*h)) =
      (h*log 2)*c₁*dyad (-0.0484625*h)+(h*log 2)*c₂*(0.15615*h+1)*dyad (-0.075*h) := by ring
  change (h*log 2)*(c₁*dyad (-0.0484625*h)+c₂*(0.15615*h+1)*dyad (-0.075*h)) ≤ _
  rw [factor]
  exact add_le_add (mul_le_mul_of_nonneg_right l1 (dyad_pos _).le)
    (mul_le_mul_of_nonneg_right l2 (dyad_pos _).le)

/-- One analytic envelope prices any subset of the actual singleton boxes. -/
theorem priced_on_ray {n : ℕ} {r : ℝ} (xp : 0 < reference n) (height : 1230 ≤ height2 n)
    (rad : 0.4949*dyad (height2 n/2) ≤ r) (T : Finset Cell)
    {rho : Cell → ℝ} (rho0 : ∀ k∈T,0 ≤ rho k) (unit : ∀ k∈T,rho k ≤ 1)
    (area : ∀ k∈T,(k.1:ℝ)+k.2 ≤ 0.55*height2 n)
    (long : ∀ k∈T,(k.1:ℝ) ≤ boundary*height2 n)
    (short : ∀ k∈T,(k.2:ℝ) ≤ 0.124*height2 n) :
    headFee n*(∑ k∈T,boxPrice (2^k.1) (2^k.2) (reference n) r (rho k)) ≤
      r/logReference n*(0.000249*0.56/(31/250)) := by
  let h := height2 n
  let y := h/1230
  let L := logReference n
  let D (k : Cell) := diagonalPrice (2^k.1) (2^k.2) r
  let P (k : Cell) := positivePrice (2^k.1) (2^k.2) (dyad h) r (rho k)
  let I (k : Cell) := ImprovedIdentityInverse.normalizedPrice (2^k.1) (2^k.2) (dyad h) r (rho k)
  let B := (2042500*y^3)*dyad (-0.0278*h)+(833000*y)*dyad (-0.038*h)+
    (341200*y)*dyad (-0.0484625*h)+(42000000*y^2)*dyad (-0.075*h)
  have h0 : 0 < h := (by norm_num : (0:ℝ) < 1230).trans_le height
  have y0 : 0 ≤ y := div_nonneg h0.le (by norm_num)
  have scale : L=h*log 2 := (height2_log n).symm
  have lp : 0 < L := by rw [scale]; positivity
  have rp : 0 < r := (mul_pos (by norm_num) (dyad_pos _)).trans_le rad
  have X : reference n=dyad h := by
    unfold dyad
    rw [rpow_def_of_pos (by norm_num),mul_comm,←scale]
    exact (exp_log xp).symm
  have bn : 0 ≤ B := by
    unfold B
    positivity [dyad_pos (-0.0278*h),dyad_pos (-0.038*h),dyad_pos (-0.0484625*h),dyad_pos (-0.075*h)]
  have raw : L*(∑ k∈T,(D k+P k+I k)) ≤ B := by
    rw [sum_add_distrib,sum_add_distrib,mul_add,mul_add,scale]
    have d := diagonal_envelope height rad T area long
    have p := positive_envelope height rad T rho0 unit area short
    have i := inv_envelope height rad T rho0 unit area short
    change (h*log 2)*(∑ k∈T,D k) ≤ (2042500*y^3)*dyad (-0.0278*h) at d
    change (h*log 2)*(∑ k∈T,P k) ≤ (833000*y)*dyad (-0.038*h) at p
    change (h*log 2)*(∑ k∈T,I k) ≤ (341200*y)*dyad (-0.0484625*h)+(42000000*y^2)*dyad (-0.075*h) at i
    unfold B
    linarith only [d,p,i]
  obtain ⟨f0,fee⟩ := fee_envelope height
  have d := decay height 4 (by linarith only [log_two_gt_d9]) decayD
  have p := decay height 2 (by linarith only [log_two_gt_d9]) decayPL
  have i := decay height 2 (a:=-0.0484625) (by linarith only [log_two_gt_d9])
    (decay_integer (m:=59) (by norm_num))
  have j := decay height 3 (a:=-0.075) (by linarith only [log_two_gt_d9])
    (decay_integer (m:=92) (by norm_num))
  have norm0 : 0 < (31/250:ℝ)/0.56 := by norm_num
  have debit : (31/250:ℝ)/0.56*headFee n*(L*(∑ k∈T,(D k+P k+I k))) ≤ 0.000249 := by
    calc
      _ ≤ (31/250:ℝ)/0.56*headFee n*B := mul_le_mul_of_nonneg_left raw (by positivity)
      _ ≤ (31/250:ℝ)/0.56*(10.735*y)*B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left fee norm0.le) bn
      _ = (31/250:ℝ)/0.56*10.735*(2042500*(y^4*dyad (-0.0278*h))+
          833000*(y^2*dyad (-0.038*h))+341200*(y^2*dyad (-0.0484625*h))+
          42000000*(y^3*dyad (-0.075*h))) := by unfold B; ring
      _ ≤ (31/250:ℝ)/0.56*10.735*(2042500*0.00000000005089+
          833000*0.00000000000000851+341200*(1/(2:ℝ)^59)+42000000*(1/(2:ℝ)^92)) := by
        gcongr
      _ ≤ _ := by norm_num
  have divided : headFee n*(∑ k∈T,(D k+P k+I k)) ≤ (0.000249*0.56/(31/250))/L := by
    apply (le_div_iff₀ lp).mpr
    have b := (le_div_iff₀ norm0).mpr (show
      headFee n*(∑ k∈T,(D k+P k+I k))*L*((31/250:ℝ)/0.56) ≤ 0.000249 from
        (show _ = (31/250:ℝ)/0.56*headFee n*(L*(∑ k∈T,(D k+P k+I k))) by ring).trans_le debit)
    exact b.trans_eq (by norm_num)
  rw [X]
  simp only [boxPrice,←mul_sum]
  change headFee n*(r*∑ k∈T,(D k+P k+I k)) ≤ _
  calc
    _ = r*(headFee n*∑ k∈T,(D k+P k+I k)) := by ring
    _ ≤ r*((0.000249*0.56/(31/250))/L) := mul_le_mul_of_nonneg_left divided rp.le
    _ = _ := by ring

private theorem forbidden_pairs_on_ray {n : ℕ} {r : ℝ} (height : 1230 ≤ height2 n)
    (rad : 0.4949*dyad (height2 n/2) ≤ r) (T : Finset Cell)
    (long : ∀ k∈T,(k.1:ℝ) ≤ boundary*height2 n)
    (short : ∀ k∈T,(k.2:ℝ) ≤ 0.124*height2 n) :
    (∑ k∈T,2*dyad k.1) ≤
      r/logReference n*(0.000000001*0.56/(31/250)) := by
  let h := height2 n
  let y := h/1230
  let L := logReference n
  have h0 : 0 < h := (by norm_num : (0:ℝ) < 1230).trans_le height
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ)<1230)).mpr height
  have y0 : 0 ≤ y := zero_le_one.trans y1
  have scale : L=h*log 2 := (height2_log n).symm
  have lp : 0 < L := by rw [scale]; positivity
  have rp : 0 < r := (mul_pos (by norm_num) (dyad_pos _)).trans_le rad
  have heq : h=1230*y := by unfold y; ring
  have hplus : h+1 ≤ 1231*y := by linarith only [heq,y1]
  have Lcap : L ≤ 853*y := by
    rw [scale,heq]
    have c := mul_le_mul_of_nonneg_right (show (1230:ℝ)*log 2 ≤ 853 by linarith only [log_two_lt_d9]) y0
    rwa [mul_right_comm] at c
  have size : (T.card:ℝ) ≤ (h+1)^2 := by
    let S := range (⌊h⌋₊+1)
    have inside : T⊆S×ˢS := by
      intro k hk
      have a := (long k hk).trans (mul_le_of_le_one_left h0.le (by norm_num [boundary] : boundary≤1))
      have b := (short k hk).trans (mul_le_of_le_one_left h0.le (by norm_num : (0.124:ℝ)≤1))
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor a)),
        mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor b))⟩
    have cards := card_le_card inside
    rw [card_product] at cards
    simp only [S,card_range] at cards
    have cast : (T.card:ℝ) ≤ ((⌊h⌋₊:ℝ)+1)^2 := by
      exact_mod_cast (show T.card ≤ (⌊h⌋₊+1)^2 by simpa only [pow_two] using cards)
    exact cast.trans (pow_le_pow_left₀ (by positivity) (add_le_add (Nat.floor_le h0.le) le_rfl) 2)
  have geometric : (∑ k∈T,2*dyad k.1) ≤ 2*(h+1)^2*dyad (boundary*h) := by
    calc
      _ ≤ ∑ _k∈T,2*dyad (boundary*h) := sum_le_sum (fun k hk => by
        exact mul_le_mul_of_nonneg_left (dyad_order (long k hk)) (by norm_num))
      _ = (T.card:ℝ)*(2*dyad (boundary*h)) := by simp
      _ ≤ _ := (mul_le_mul_of_nonneg_right size (by positivity [dyad_pos (boundary*h)])).trans_eq (by ring)
  have anchor := decay height 3 (a:=-0.0556) (by linarith only [log_two_gt_d9])
    (decay_integer (m:=68) (by norm_num))
  have de0 := (dyad_pos (-0.0556*h)).le
  have debit : (31/250:ℝ)/0.56*(2*(h+1)^2*L/0.4949)*dyad (-0.0556*h) ≤ 0.000000001 := by
    calc
      _ ≤ (31/250:ℝ)/0.56*(2*(1231*y)^2*(853*y)/0.4949)*dyad (-0.0556*h) := by
        gcongr
      _ = (31/250:ℝ)/0.56*(2*1231^2*853/0.4949)*(y^3*dyad (-0.0556*h)) := by ring
      _ ≤ (31/250:ℝ)/0.56*(2*1231^2*853/0.4949)*(1/(2:ℝ)^68) :=
        mul_le_mul_of_nonneg_left anchor (by norm_num)
      _ ≤ _ := by norm_num
  have envelope : (2*(h+1)^2*L/0.4949)*dyad (-0.0556*h) ≤ 0.000000001*0.56/(31/250) := by
    have b := (le_div_iff₀ (by norm_num : (0:ℝ) < (31/250)/0.56)).mpr
      ((show ((2*(h+1)^2*L/0.4949)*dyad (-0.0556*h))*((31/250:ℝ)/0.56) =
        (31/250:ℝ)/0.56*(2*(h+1)^2*L/0.4949)*dyad (-0.0556*h) by ring).trans_le debit)
    exact b.trans_eq (by norm_num)
  refine geometric.trans ?_
  rw [show boundary*h=-0.0556*h+h/2 by unfold boundary; ring,dyad_add]
  calc
    _ = (dyad (h/2)*0.4949)/L*((2*(h+1)^2*L/0.4949)*dyad (-0.0556*h)) := by
      field_simp [lp.ne']
    _ ≤ r/L*((2*(h+1)^2*L/0.4949)*dyad (-0.0556*h)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity [dyad_pos (-0.0556*h)])
      apply div_le_div_of_nonneg_right _ lp.le
      simpa only [mul_comm] using rad
    _ ≤ _ := mul_le_mul_of_nonneg_left envelope (div_nonneg rp.le lp.le)

private theorem actual_short_cap {n : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (large : 3 ≤ cutoff n) (rows : (headShortCoordinates n boundary terminal k).Nonempty) :
    (k.2:ℝ) ≤ 0.124*height2 n := by
  obtain ⟨m,hm⟩ := rows
  have word := head_short_word hm
  have read := head_row_valid large hm
  have prime := ScoreSievePhysicalPackets.row_word_prime read.1 (show m∈ScoreSievePhysicalPackets.rowWord m by simp [word])
  have p0 : 0 < (m:ℝ) := Nat.cast_pos.mpr read.2.2.pos
  have lo := log_le_log (Nat.cast_pos.mpr (show 0 < (2:ℕ)^k.2 by positivity))
    (show ((2^k.2:ℕ):ℝ) ≤ (m:ℝ) by exact_mod_cast (mem_Ico.mp read.2.1).1)
  have up := log_le_log p0 (mem_ordinarySet.mp prime).2.2.le
  rw [log_exp] at up
  push_cast at lo
  rw [log_pow] at lo
  apply le_of_mul_le_mul_of_pos_right _ (log_pos (by norm_num : (1:ℝ)<2))
  rw [mul_assoc,height2_log]
  change log (m:ℝ) ≤ (31/250:ℝ)*logReference n at up
  exact lo.trans (by simpa only [show (31/250:ℝ)=0.124 by norm_num] using up)

theorem singleton_on_ray {n A B : ℕ} {terminal : ℕ → ℤ}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (wide : 2 ≤ B-A) (height : 1230 ≤ height2 n) (large : 3 ≤ cutoff n)
    (choices : ∀ q∈ordinarySet (reference n),∃ w>0,(terminal q,w)∈law q)
    (rad : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ))
    (K : Finset Cell) (inside : K⊆boxesAt n 0 boundary terminal) (long0 : ∀ k∈K,0<k.1) :
    let W := shiftWidth (logReference n)
    (∑ k∈K, |triangularMean W (fun s => headContribution n A B s boundary terminal k)|) ≤
      ((halfRadius (B-A):ℝ)/logReference n)*(0.00025*0.56/(31/250)) := by
  intro W
  let S := K.filter fun k => (headShortCoordinates n boundary terminal k).Nonempty
  let price (k : Cell) := boxPrice (2^k.1) (2^k.2) (reference n)
    (halfRadius (B-A):ℝ) (density n terminal k)
  let r : ℝ := halfRadius (B-A)
  have W0 : 0 < W := by simp [W,shiftWidth]
  have logL := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ)≤2))
  rw [height2_log] at logL
  have hL : 846 ≤ logReference n := by linarith only [logL,Real.log_two_gt_d9]
  have sub : S⊆boxesAt n 0 boundary terminal := (filter_subset _ _).trans inside
  have area (k : Cell) (hk : k∈S) : (k.1:ℝ)+k.2 ≤ 0.55*height2 n :=
    (OccupiedBoxGeometry.box_bounds_at (le_trans (by norm_num) hL) (by norm_num [boundary]) choices (sub hk)).2.2
  have long (k : Cell) (hk : k∈S) : (k.1:ℝ) ≤ boundary*height2 n :=
    (OccupiedBoxGeometry.box_bounds_at (le_trans (by norm_num) hL) (by norm_num [boundary]) choices (sub hk)).1
  have short (k : Cell) (hk : k∈S) : (k.2:ℝ) ≤ 0.124*height2 n :=
    actual_short_cap large (mem_filter.mp hk).2
  have rho0 (k : Cell) (_hk : k∈S) : 0 ≤ density n terminal k :=
    div_nonneg (Nat.cast_nonneg _) (dyad_pos _).le
  have unit (k : Cell) (_hk : k∈S) : density n terminal k ≤ 1 := by
    have rows : headShortCoordinates n boundary terminal k ⊆ Ico (2^k.2) (2*2^k.2) := by
      intro m hm
      exact (head_row_valid large hm).2.1
    have c := card_le_card rows
    rw [Nat.card_Ico,show 2*2^k.2-2^k.2=(2:ℕ)^k.2 by omega] at c
    unfold density
    apply (div_le_one (dyad_pos _)).mpr
    rw [←cast_axis]
    exact_mod_cast c
  have reduce : (∑ k∈S,|triangularMean W (fun s => headContribution n A B s boundary terminal k)|) =
      ∑ k∈K,|triangularMean W (fun s => headContribution n A B s boundary terminal k)| := by
    apply sum_subset (filter_subset _ _)
    intro k hk off
    have empty : headShortCoordinates n boundary terminal k = ∅ :=
      not_nonempty_iff_eq_empty.mp (fun live => off (mem_filter.mpr ⟨hk,live⟩))
    simp only [headContribution,empty,sum_empty,mean_const W0,abs_zero]
  have point (k : Cell) (hk : k∈S) :
      |triangularMean W (fun s => headContribution n A B s boundary terminal k)| ≤
        headFee n*price k+2*dyad k.1 :=
    abs_mean_le W0 (fun u _ v _ => head_price_point theta hn ha hab hb hL wide large choices
      (sub hk) (long0 _ (mem_filter.mp hk).1))
  rw [←reduce]
  calc
    _ ≤ (∑ k∈S,(headFee n*price k+2*dyad k.1)) := sum_le_sum point
    _ = headFee n*(∑ k∈S,price k)+(∑ k∈S,2*dyad k.1) := by rw [sum_add_distrib,←mul_sum]
    _ ≤ (r/logReference n)*(0.000249*0.56/(31/250))+
          (r/logReference n)*(0.000000001*0.56/(31/250)) :=
        add_le_add (priced_on_ray (by positivity) height rad S rho0 unit area long short)
          (forbidden_pairs_on_ray height rad S long short)
    _ ≤ _ := by
      rw [←mul_add]
      apply mul_le_mul_of_nonneg_left (by norm_num)
      exact div_nonneg (Nat.cast_nonneg _) (by linarith only [hL])

#print axioms singleton_on_ray

#print axioms diagonal_envelope
#print axioms positive_envelope
#print axioms inv_envelope

end
end OppermannP2.ShiftedSingletonScalar1230
