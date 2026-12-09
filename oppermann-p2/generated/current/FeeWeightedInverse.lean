import ShiftedWindowAt968
import OccupiedBoxGeometry
import OppermannP2.Analytic.HeadTail.HeadTailAddressesAudit
import OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit
import Batteries.Tactic.OpenPrivate

/-! The comparison fee grows by three powers of height. Paying that
growth inside the inverse moment still gives a uniform bound from 1398. -/

namespace OppermannP2.FeeWeightedInverse

open Finset Real LegendreP2 TentTailCount
open PrefixCrossedMomentsAudit (dyad)
open TailHeight (height2 height2_log)
open LegendreP2.FullScore (Cell)
open HeadTailAddresses (addressSize)
open private dyad_pos dyad_order dyad_rpow G_pos from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private tailFee log_fee_anchor from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit
open private invTwoThreeQuarters from OppermannP2.Analytic.HeadTail.ScoreSievePrefixFrequencyFeesExperiment

noncomputable section

/-- Anchor a degree-k polynomial times a dyadic exponential at any
positive height where the exponential slope dominates. -/
theorem anchored {h h₀ rate : ℝ} (h₀p : 0 < h₀) (left : h₀ ≤ h) (degree : ℕ)
    (fast : (degree:ℝ)/h₀+log 2*rate ≤ 0) :
    (h/h₀)^degree*dyad (rate*h) ≤ dyad (rate*h₀) := by
  have y0 : 0 ≤ h/h₀ := div_nonneg (h₀p.le.trans left) h₀p.le
  have ratio : h/h₀ ≤ exp ((h-h₀)/h₀) := by
    rw [show h/h₀ = (h-h₀)/h₀+1 by field_simp; ring]
    exact add_one_le_exp _
  have power := pow_le_pow_left₀ y0 ratio degree
  rw [← exp_nat_mul] at power
  simp only [dyad,rpow_def_of_pos (show 0 < (2:ℝ) by norm_num)]
  refine (mul_le_mul_of_nonneg_right power (exp_pos _).le).trans ?_
  rw [← exp_add]
  apply exp_le_exp.mpr
  have drop := mul_nonpos_of_nonpos_of_nonneg fast (sub_nonneg.mpr left)
  rw [show (degree:ℝ)*((h-h₀)/h₀) = ((degree:ℝ)/h₀)*(h-h₀) by ring]
  nlinarith only [drop]

theorem comparison_ray {h h₀ : ℝ} (h₀p : 0 < h₀) (left : h₀ ≤ h)
    (floorLog : h₀*log 2 ≤ 1000) :
    ScoreSieveWordMasks.comparisonCost (1104*(h*log 2)+4) ≤ 5.49*(h/h₀) := by
  let y := h/h₀
  have yp : 0 < y := div_pos (h₀p.trans_le left) h₀p
  have y1 : 1 ≤ y := (one_le_div h₀p).mpr left
  have scale : h*log 2 = (h₀*log 2)*y := by unfold y; field_simp
  have size : (1104:ℝ)*(h*log 2)+4 ≤ (1104*1000+4)*y := by
    rw [scale]
    have comp := mul_le_mul_of_nonneg_right floorLog yp.le
    linarith only [comp,y1]
  have hP := h₀p.trans_le left
  have lnP : (0:ℝ) < log 2 := log_pos (by norm_num)
  have main := log_le_log (by positivity : (0:ℝ) < 1104*(h*log 2)+4) size
  rw [log_mul (by norm_num : (1104*1000+4:ℝ)≠0) yp.ne'] at main
  have growth := log_le_sub_one_of_pos yp
  have logarithm : log (1104*(h*log 2)+4) ≤ 13.96875+(y-1) :=
    main.trans (add_le_add log_fee_anchor growth)
  change 1.02+0.32*log (1104*(h*log 2)+4) ≤ 5.49*y
  linarith only [logarithm,y1]

private theorem half_coefficient :
    (2*sqrt 2*6.27/(0.4949:ℝ)^(1/2:ℝ)) ≤ 25.3 := by
  rw [← sqrt_eq_rpow]
  have hi : sqrt (2:ℝ) ≤ 1.415 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have lo : (0.703:ℝ) ≤ sqrt 0.4949 := (le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [hi,lo]

private theorem geometric_threeQuarters : PrefixCrossedMomentsAudit.G (3/4) ≤ 2.468 := by
  have upper : dyad (-(3/4)) ≤ 0.5946036 := by
    unfold dyad
    rw [show (-(3/4):ℝ) = 5/4-2 by norm_num]
    exact invTwoThreeQuarters.trans (by norm_num)
  unfold PrefixCrossedMomentsAudit.G
  exact (inv_anti₀ (by norm_num : 0 < (1:ℝ)-0.5946036) (sub_le_sub_left upper 1)).trans
    (by norm_num)

theorem weighted_inverse_budget {h : ℝ} (height : 1398 ≤ h) :
    tailFee (ScoreSieveWordMasks.comparisonCost (1104*(h*log 2)+4))*ImprovedInverseMoments.inverseBudget 0.4949 h
      ≤ 0.000000000004 := by
  let y := h/1398
  let J := ScoreSieveWordMasks.comparisonCost (1104*(h*log 2)+4)
  let C₁ : ℝ := 0.694*1398*25.3*2.468*6.2853
  let C₂ : ℝ := 0.694*256*1398^2
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ)≤1398).trans height
  have y0 : 0 ≤ y := by unfold y; positivity
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ) < 1398)).mpr height
  have J0 : 0 ≤ J := by
    unfold J ScoreSieveWordMasks.comparisonCost
    have address : (1:ℝ) ≤ 1104*(h*log 2)+4 := by
      have a : (0:ℝ) ≤ h*log 2 := by positivity
      linarith only [a]
    have log0 := log_nonneg address
    positivity
  have Jcap := comparison_ray (h₀ := 1398) (by norm_num) height (by linarith only [log_two_lt_d9])
  have fee : tailFee J ≤ 1297*y^3 := by
    have inner : 2*J+1 ≤ 11.98*y := by
      change J ≤ 5.49*y at Jcap
      linarith only [Jcap,y1]
    unfold tailFee
    calc
      _ ≤ 1.644*(((5.49:ℝ)*y*(11.98*y))*(11.98*y)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mul_le_mul _ inner (by positivity) (by positivity)
        exact mul_le_mul Jcap inner (by positivity) (by positivity)
      _ ≤ _ := by
        rw [show (1.644:ℝ)*(((5.49:ℝ)*y*(11.98*y))*(11.98*y)) =
          (1.644*5.49*11.98*11.98:ℝ)*y^3 by ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have L0 : 0 ≤ h*log 2 := by positivity
  have Lh : h*log 2 ≤ 0.694*h :=
    (mul_le_mul_of_nonneg_left (by linarith only [log_two_lt_d9] : log (2:ℝ) ≤ 0.694) h0).trans_eq (by ring)
  have halfGeom : PrefixCrossedMomentsAudit.G (1/4) ≤ 6.2853 := by
    simpa only [PrefixCrossedMomentsAudit.G,dyad,neg_div] using PrefixCrossedConstantsAudit.geometric_quarter
  have hb : ImprovedInverseMoments.halfBudget 0.4949 h ≤ 25.3*2.468*6.2853*dyad (-0.0484625*h) := by
    unfold ImprovedInverseMoments.halfBudget
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul half_coefficient geometric_threeQuarters (G_pos (by norm_num)).le (by norm_num))
        halfGeom (G_pos (by norm_num)).le (by norm_num)) (dyad_pos _).le
  have tb : ImprovedInverseMoments.threeQuartersBudget 0.4949 h ≤ 256*h*dyad (-0.075*h) := by
    have g : PrefixCrossedMomentsAudit.G 1 = 2 := by
      unfold PrefixCrossedMomentsAudit.G dyad
      rw [rpow_neg_one]
      norm_num
    have lam : (0.4949:ℝ) ≤ (0.4949:ℝ)^(3/4:ℝ) := by
      simpa using rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 0.4949)
        (by norm_num : (0.4949:ℝ) ≤ 1) (by norm_num : (3/4:ℝ) ≤ 1)
    have coeff : (4*15.2/(0.4949:ℝ)^(3/4:ℝ))*2 ≤ 256 := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [lam]
    have q : (0.15615:ℝ)*h+1 ≤ h := by linarith only [height]
    unfold ImprovedInverseMoments.threeQuartersBudget
    rw [g]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul coeff q (by positivity : 0 ≤ (0.15615:ℝ)*h+1) (by norm_num)) (dyad_pos _).le
  have half0 : 0 ≤ ImprovedInverseMoments.halfBudget 0.4949 h := by
    unfold ImprovedInverseMoments.halfBudget
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (G_pos (by norm_num)).le)
      (G_pos (by norm_num)).le) (dyad_pos _).le
  have third0 : 0 ≤ ImprovedInverseMoments.threeQuartersBudget 0.4949 h := by
    unfold ImprovedInverseMoments.threeQuartersBudget
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (G_pos (by norm_num)).le)
      (by positivity)) (dyad_pos _).le
  have main : ImprovedInverseMoments.inverseBudget 0.4949 h ≤
      C₁*y*dyad (-0.0484625*h)+C₂*y^2*dyad (-0.075*h) := by
    unfold ImprovedInverseMoments.inverseBudget
    refine (mul_le_mul Lh (add_le_add hb tb) (add_nonneg half0 third0) (by positivity)).trans_eq ?_
    unfold C₁ C₂ y
    ring
  have ray₁ := anchored (h₀ := 1398) (rate := -0.0484625) (by norm_num) height 4
    (by linarith only [log_two_gt_d9])
  have ray₂ := anchored (h₀ := 1398) (rate := -0.075) (by norm_num) height 5
    (by linarith only [log_two_gt_d9])
  have firstAnchor : dyad (-0.0484625*1398) ≤ 1/(2:ℝ)^67 := by
    refine (dyad_order (show -0.0484625*1398 ≤ -(67:ℝ) by norm_num)).trans_eq ?_
    unfold dyad
    rw [rpow_neg (by norm_num),one_div]
    congr 1
    simpa only [Nat.cast_ofNat] using (rpow_natCast (2:ℝ) 67)
  have secondAnchor : dyad (-0.075*1398) ≤ 1/(2:ℝ)^104 := by
    refine (dyad_order (show -0.075*1398 ≤ -(104:ℝ) by norm_num)).trans_eq ?_
    unfold dyad
    rw [rpow_neg (by norm_num),one_div]
    congr 1
    simpa only [Nat.cast_ofNat] using (rpow_natCast (2:ℝ) 104)
  change tailFee J*ImprovedInverseMoments.inverseBudget 0.4949 h ≤ _
  calc
    _ ≤ (1297*y^3)*(C₁*y*dyad (-0.0484625*h)+C₂*y^2*dyad (-0.075*h)) :=
      mul_le_mul fee main (mul_nonneg L0 (add_nonneg half0 third0)) (by positivity)
    _ = 1297*(C₁*(y^4*dyad (-0.0484625*h))+C₂*(y^5*dyad (-0.075*h))) := by ring
    _ ≤ 1297*(C₁*(1/(2:ℝ)^67)+C₂*(1/(2:ℝ)^104)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add (mul_le_mul_of_nonneg_left (ray₁.trans firstAnchor) (by unfold C₁; positivity))
        (mul_le_mul_of_nonneg_left (ray₂.trans secondAnchor) (by unfold C₂; positivity))
    _ ≤ _ := by norm_num [C₁,C₂]

/-- The two inverse terms with their actual comparison fee and Euler
volume normalization, for an occupied-box window on the lower ray. -/
theorem weighted_occupied_from_window {n A B s : ℕ} {terminal : ℕ → ℤ} {T : Finset Cell}
    {rho : Cell → ℝ} (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (xp : 0 < reference n) (height : 1398 ≤ height2 n)
    (length : 0.99*sqrt (reference n) ≤ ((B-A:ℕ):ℝ))
    (choices : ∀ q ∈ ScoreSievePhysicalAxes.ordinarySet (reference n),
      ∃ w > 0, (terminal q,w) ∈ EulerScoreLaw.law q)
    (covered : T ⊆ OccupiedSupport.boxes n s terminal)
    (rho0 : ∀ k ∈ T, 0 ≤ rho k) (unit : ∀ k ∈ T, rho k ≤ 1) :
    let r : ℝ := halfRadius (B-A)
    (r*tailFee (ScoreSieveWordMasks.comparisonCost (addressSize n)))*
      (∑ k ∈ T, ImprovedIdentityInverse.normalizedPrice (2^k.1) (2^k.2) (reference n) r (rho k)) ≤
      0.000000000001*(r*Volume.sieveVolume (cutoff n)) := by
  intro r
  let h := height2 n
  let L := logReference n
  let J := ScoreSieveWordMasks.comparisonCost (addressSize n)
  let V := Volume.sieveVolume (cutoff n)
  have Lh : L = h*log 2 := (height2_log n).symm
  have Lmin : 968 ≤ L := ShiftedWindowAt968.log_floor height
  have Lp : 0 < L := by linarith only [Lmin]
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ) ≤ 1398).trans height
  have X : reference n = dyad h := by
    unfold dyad
    rw [rpow_def_of_pos (by norm_num),mul_comm,← Lh,exp_log xp]
  have root : sqrt (reference n) = dyad (h/2) := by
    rw [X,sqrt_eq_rpow,dyad_rpow]
    congr 1
    ring
  obtain ⟨_,radius,_⟩ := ShiftedWindowAt968.rounded_radius Lmin length
  rw [root] at radius
  have fit (k : Cell) (hk : k ∈ T) :=
    OccupiedBoxGeometry.box_bounds (by linarith only [Lmin]) choices (covered hk)
  have sums := ImprovedInverseMoments.normalized_sum T h0 (by norm_num) radius rho0 unit
    (fun k hk => (fit k hk).2.2) (fun k hk => (fit k hk).2.1)
  have J0 : 0 ≤ J := by
    unfold J ScoreSieveWordMasks.comparisonCost addressSize
    have raw : (1:ℝ) ≤ 1104*L+4 := by linarith only [Lmin]
    have ln := log_nonneg raw
    change 0 ≤ 1.02+0.32*log (1104*L+4)
    positivity
  have fee0 : 0 ≤ tailFee J := by unfold tailFee; positivity
  have r0 : 0 ≤ r := by unfold r; positivity
  have weighted := weighted_inverse_budget height
  have Jread : J = ScoreSieveWordMasks.comparisonCost (1104*(h*log 2)+4) := by
    unfold J addressSize
    change ScoreSieveWordMasks.comparisonCost (1104*L+4) = _
    rw [Lh]
  rw [← Jread] at weighted
  have vol := ShiftedMainGeometry.volume_lower_at_968 theta Lmin
  have scale : (0.000000000004:ℝ)/L ≤ 0.000000000001*V := by
    apply (div_le_iff₀ Lp).mpr
    change (14/25:ℝ) < V*((31/250:ℝ)*L) at vol
    have converted := mul_lt_mul_of_pos_left vol (by norm_num : 0 < (0.000000000001:ℝ)/(31/250))
    linarith only [converted]
  rw [X]
  calc
    _ ≤ (r*tailFee J)*(ImprovedInverseMoments.halfBudget 0.4949 h+
      ImprovedInverseMoments.threeQuartersBudget 0.4949 h) :=
      mul_le_mul_of_nonneg_left sums (mul_nonneg r0 fee0)
    _ = (r/L)*(tailFee J*ImprovedInverseMoments.inverseBudget 0.4949 h) := by
      unfold ImprovedInverseMoments.inverseBudget
      rw [← Lh]
      field_simp
    _ ≤ (r/L)*0.000000000004 := mul_le_mul_of_nonneg_left weighted (by positivity)
    _ = r*(0.000000000004/L) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left scale r0).trans_eq (by ring)

#print axioms comparison_ray
#print axioms weighted_inverse_budget
#print axioms weighted_occupied_from_window

end
end OppermannP2.FeeWeightedInverse
