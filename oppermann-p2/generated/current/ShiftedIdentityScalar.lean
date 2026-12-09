import ShiftedIdentityMoments
import Batteries.Tactic.OpenPrivate

/-! One outward calculation for the diagonal and positive terms. Their
exponential decay pays the polynomial comparison cost on the whole ray. -/
namespace OppermannP2.ShiftedIdentityScalar

open Real ShiftedIdentityMoments
open HeadTailLowScalar (diagonalWidth diagonalRoot)
open HeadTailWindowMoment (lowerEdge windowGamma windowMoment)
open PrefixCrossedMomentsAudit (dyad)
open private dyad_pos dyad_order dyad_add pow_dyad from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private dyad_bound window_cap windowPolynomial linCap epsCap Ubase inverse_rpow_bound window_nonneg
  from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit

noncomputable section

private theorem gamma_P {h : ℝ} (height : 1398 ≤ h) :
    windowGamma 0.1041 0.0132 h ≤ (1+0.000005762)/2 := by
  have e : dyad (-0.01245*1398) ≤ 0.000005762 :=
    dyad_bound (-17.4051) 0.000005762 (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have u : dyad (-0.01245*h) ≤ 0.000005762 :=
    (rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonpos_left height (by norm_num : (-0.01245:ℝ) ≤ 0))).trans e
  simpa only [windowGamma,show 3*0.0132-0.1041/2 = (-0.01245:ℝ) by norm_num] using
    (div_le_div_of_nonneg_right (add_le_add (le_refl (1:ℝ)) u) (by norm_num : (0:ℝ)≤2))

theorem window_positive_cap {h : ℝ} (height : 1398 ≤ h) :
    windowMoment (1/2) 0.1041 0.0132 h 0.0005 ≤ 0.05180 := by
  have L := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ)≤2))
  have edge : (37.6459:ℝ) ≤ lowerEdge 0.1041 0.0132 h 0.0005 := by
    unfold lowerEdge
    rw [mul_assoc]
    linarith only [L,Real.log_two_gt_d9]
  have tail : dyad (-(1/2)*(0.0132*h)) ≤ 0.0016691 := by
    rw [show -(1/2:ℝ)*(0.0132*h) = -0.0066*h by ring]
    refine (rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonpos_left height (by norm_num : (-0.0066:ℝ)≤0))).trans ?_
    exact dyad_bound (-9.2268) 0.0016691 (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have q : dyad (-(1/2)) ≤ 0.70710679 :=
    dyad_bound (-1/2) 0.70710679 (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have g : PrefixCrossedMomentsAudit.G (1/2) ≤ 3.41422 := by
    simpa only [PrefixCrossedMomentsAudit.G,dyad,neg_div] using PrefixCrossedConstantsAudit.geometric_half
  exact (window_cap (by norm_num [Ubase]) edge q g (gamma_P height) tail (by norm_num)).trans
    (by norm_num [windowPolynomial,linCap,epsCap])

private theorem decay_D : dyad (-0.02705*1398) ≤ 0.0000000000041332 :=
  dyad_bound (-37.8159) 0.0000000000041332 (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem decay_P : dyad (-0.021925*1398) ≤ 0.00000000059305 :=
  dyad_bound (-30.65115) 0.00000000059305 (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem radius_D : (0.4949:ℝ)^(-1/2:ℝ) ≤ 1.4215 := by
  have b := inverse_rpow_bound (x:=0.4949) (u:=1.4215) (m:=1) (n:=2)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
  simpa only [Nat.cast_one,Nat.cast_ofNat] using b

private theorem radius_P : (0.4949:ℝ)^(-5/4:ℝ) ≤ 2.40910 := by
  have b := inverse_rpow_bound (x:=0.4949) (u:=2.40910) (m:=5) (n:=4)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
  exact b

def fee (h : ℝ) : ℝ :=
  1.644*HeadTailBoxKernel.tailFee 1 (ScoreSieveWordMasks.comparisonCost (1104*(h*log 2)+4))

theorem fee_nonneg {h : ℝ} (height : 1398 ≤ h) : 0 ≤ fee h := by
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ)≤1398).trans height
  have L0 : 0 ≤ h*log 2 := by positivity
  have address : (1:ℝ) ≤ 1104*(h*log 2)+4 := by linarith only [L0]
  unfold fee HeadTailBoxKernel.tailFee ScoreSieveWordMasks.comparisonCost
  have pos := log_nonneg address
  simp only [ite_true]
  positivity

private theorem fee_growth {h : ℝ} (height : 1398 ≤ h) : fee h ≤ 1295.36*(h/1398)^3 := by
  let y := h/1398
  let J := ScoreSieveWordMasks.comparisonCost (1104*(h*log 2)+4)
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ)<1398)).mpr height
  have y0 : 0 ≤ y := zero_le_one.trans y1
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ)≤1398).trans height
  have L0 : 0 ≤ h*log 2 := by positivity
  have address : (1:ℝ) ≤ 1104*(h*log 2)+4 := by linarith only [L0]
  have J0 : 0 ≤ J := by
    unfold J ScoreSieveWordMasks.comparisonCost
    have pos := log_nonneg address
    positivity
  have Jcap : J ≤ 5.49*y := FeeWeightedInverse.comparison_ray (by norm_num) height
    (by linarith only [Real.log_two_lt_d9])
  have inner : 2*J+1 ≤ 11.98*y := by linarith only [Jcap,y1]
  change 1.644*(J*(2*J+1)^2) ≤ _
  calc
    _ ≤ 1.644*((5.49*y)*(11.98*y)^2) := by gcongr
    _ = (1.644*5.49*(11.98:ℝ)^2)*y^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

private theorem diagonal_root_growth {h : ℝ} (height : 1398 ≤ h) : diagonalRoot h ≤ 9.347*(h/1398) := by
  let y := h/1398
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ)<1398)).mpr height
  have y0 : 0 ≤ y := zero_le_one.trans y1
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ)≤1398).trans height
  have eq : h=1398*y := by unfold y; ring
  have log2 := mul_le_mul_of_nonneg_left (Real.log_two_lt_d9.le)
    (by positivity : (0:ℝ)≤0.0791*h+0.5+3.41422)
  have fit : 8+(0.0791*h+0.5+3.41422)*log 2 ≤ 9.347^2*y := by
    rw [eq] at log2 ⊢
    linarith only [log2,y1]
  have pow : y ≤ y*y := by simpa only [one_mul] using mul_le_mul_of_nonneg_right y1 y0
  unfold diagonalRoot
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,fit.trans ?_⟩
  change 9.347^2*y ≤ (9.347*y)^2
  calc
    _ ≤ 9.347^2*(y*y) := mul_le_mul_of_nonneg_left pow (by norm_num)
    _ = _ := by ring

private theorem diagonal_width_growth {h : ℝ} (height : 1398 ≤ h) : diagonalWidth h ≤ 75.847*(h/1398) := by
  let y := h/1398
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ)<1398)).mpr height
  have eq : h=1398*y := by unfold y; ring
  unfold diagonalWidth
  change 0.05*h+3.4+1+1.54693 ≤ 75.847*y
  linarith only [y1,eq]

private theorem log_growth {h : ℝ} (height : 1398 ≤ h) : h*log 2 ≤ 969.02*(h/1398) := by
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ)≤1398).trans height
  have b := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le h0
  linarith only [b,h0]

theorem weighted_diagonal {h : ℝ} (height : 1398 ≤ h) :
    (31/250:ℝ)/0.56*(h*log 2)*fee h*diagonalBudget h ≤ 0.003103949 := by
  let y := h/1398
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ)<1398)).mpr height
  have y0 : 0 ≤ y := zero_le_one.trans y1
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ)≤1398).trans height
  have d0 := (dyad_pos (-0.02705*h)).le
  have a := FeeWeightedInverse.anchored (h₀:=1398) (rate:=-0.02705) (by norm_num) height 6
    (by linarith only [Real.log_two_gt_d9])
  have growth := log_growth height
  have feeCap := fee_growth height
  have fee0 := fee_nonneg height
  have widthCap := diagonal_width_growth height
  have root := diagonal_root_growth height
  have width0 : 0 ≤ diagonalWidth h := by unfold diagonalWidth; positivity
  have root0 : 0 ≤ diagonalRoot h := sqrt_nonneg _
  let C : ℝ := (31/250)/0.56*969.02*1295.36*75.847*3.41422*9.347*(6.27/8)*1.4215
  calc
    _ ≤ (31/250:ℝ)/0.56*(969.02*y)*(1295.36*y^3)*
        ((75.847*y)*3.41422*(9.347*y)*(6.27/8)*1.4215*dyad (-0.02705*h)) := by
      unfold diagonalBudget
      gcongr
      exact radius_D
    _ = C*(y^6*dyad (-0.02705*h)) := by unfold C; ring
    _ ≤ C*dyad (-0.02705*1398) := mul_le_mul_of_nonneg_left a (by unfold C; norm_num)
    _ ≤ C*0.0000000000041332 := mul_le_mul_of_nonneg_left decay_D (by unfold C; norm_num)
    _ ≤ _ := by unfold C; norm_num

def taper (h : ℝ) : ℝ := dyad (-0.015*(h-1398))

theorem taper_at_start {h : ℝ} (height : 1398 ≤ h) : taper h ≤ 1 := by
  have order : -0.015*(h-1398) ≤ (0:ℝ) := by linarith only [height]
  simpa only [taper,dyad,rpow_zero] using dyad_order order

theorem taper_at_1442 {h : ℝ} (height : 1442 ≤ h) : taper h ≤ 0.71 := by
  have order : -0.015*(h-1398) ≤ (-1/2:ℝ) := by linarith only [height]
  refine (dyad_order order).trans ?_
  apply le_of_sq_le_sq _ (by norm_num : (0:ℝ)≤0.71)
  rw [pow_dyad,show (-1/2:ℝ)*(2:ℕ)= -1 by norm_num]
  unfold dyad
  rw [rpow_neg (by norm_num : (0:ℝ)≤2),rpow_one]
  norm_num

theorem weighted_positive_tapered {h : ℝ} (height : 1398 ≤ h) :
    (31/250:ℝ)/0.56*(h*log 2)*fee h*positiveBudget h ≤ 0.002446013*taper h := by
  let y := h/1398
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ)<1398)).mpr height
  have y0 : 0 ≤ y := zero_le_one.trans y1
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ)≤1398).trans height
  have d0 := (dyad_pos (-0.021925*h)).le
  have a := FeeWeightedInverse.anchored (h₀:=1398) (rate:=-0.006925) (by norm_num) height 4
    (by linarith only [Real.log_two_gt_d9])
  have decay : y^4*dyad (-0.021925*h) ≤ dyad (-0.021925*1398)*taper h := by
    have sourced := mul_le_mul_of_nonneg_right a (dyad_pos (-0.015*h)).le
    rw [mul_assoc,←dyad_add,
      show (-0.006925:ℝ)*h+(-0.015)*h = -0.021925*h by ring] at sourced
    apply sourced.trans_eq
    rw [taper,←dyad_add,←dyad_add]
    congr 1
    ring
  have growth := log_growth height
  have feeCap := fee_growth height
  have fee0 := fee_nonneg height
  have sqrtBound : sqrt (2:ℝ) ≤ 1.414214 := (sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  have root := window_positive_cap height
  have window0 : 0 ≤ windowMoment (1/2) 0.1041 0.0132 h 0.0005 := by
    apply window_nonneg (by norm_num)
    unfold lowerEdge
    rw [mul_assoc]
    have lower := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ)≤2))
    linarith only [lower,Real.log_two_gt_d9]
  let C : ℝ := (31/250)/0.56*969.02*1295.36*3.41422*0.05180*24.6*1.414214*2.40910
  calc
    _ ≤ (31/250:ℝ)/0.56*(969.02*y)*(1295.36*y^3)*
        (3.41422*0.05180*24.6*1.414214*2.40910*dyad (-0.021925*h)) := by
      unfold positiveBudget
      gcongr
      exact radius_P
    _ = C*(y^4*dyad (-0.021925*h)) := by unfold C; ring
    _ ≤ C*(dyad (-0.021925*1398)*taper h) := mul_le_mul_of_nonneg_left decay (by unfold C; norm_num)
    _ ≤ C*(0.00000000059305*taper h) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right decay_P (dyad_pos _).le) (by unfold C; norm_num)
    _ ≤ _ := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by unfold C; norm_num) (dyad_pos _).le

theorem weighted_positive {h : ℝ} (height : 1398 ≤ h) :
    (31/250:ℝ)/0.56*(h*log 2)*fee h*positiveBudget h ≤ 0.002446013 :=
  (weighted_positive_tapered height).trans
    ((mul_le_mul_of_nonneg_left (taper_at_start height) (by norm_num)).trans_eq (mul_one _))

#print axioms weighted_diagonal
#print axioms weighted_positive
#print axioms weighted_positive_tapered

end
end OppermannP2.ShiftedIdentityScalar
