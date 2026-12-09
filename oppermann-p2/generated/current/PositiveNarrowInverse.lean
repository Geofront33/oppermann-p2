import PositiveNarrowTransport
import Batteries.Tactic.OpenPrivate

namespace OppermannP2.PositiveNarrowInverse

open Finset Real
open LegendreP2.FullScore (Cell)
open PrefixCrossedMomentsAudit (dyad)
open TailHeight (height2 height2_log)
open TentTailCount (reference logReference cutoff)
open EulerScoreLaw (law)
open ScoreSievePhysicalAxes (ordinarySet)
open ScoreSieveWordMasks (comparisonCost)
open HeadTailBoxKernel (tailFee)
open PositiveNarrowTransport (rho inversePart actualNorm rho_nonneg rho_le_one
  actualNorm_universal actualNorm_nonneg)
open PositiveNarrowPrice (fee)
open ImprovedIdentityInverse (normalizedPrice normalized_price_le normalized_price_eq)
open ImprovedInverseMoments (mixed_moment level_moment)
open private dyad_add dyad_pos dyad_order dyad_rpow G_pos
  from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private dyad_bound from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit
open private axis_scaling G_one threeQuarters_coefficient_le from ImprovedInverseMoments
open private half_coefficient geometric_threeQuarters from FeeWeightedInverse
open private fee_growth comparison_nonneg from PositiveNarrowPrice
open private power_axis from PositiveNarrowTransport

noncomputable section

def inverseBudget (h : ℝ) : ℝ :=
  400*dyad (-0.0479*h)+256*h*dyad (-0.075*h)

private theorem halfGeom : PrefixCrossedMomentsAudit.G (1/4) ≤ 6.2853 := by
  simpa only [PrefixCrossedMomentsAudit.G,dyad,neg_div] using PrefixCrossedConstantsAudit.geometric_quarter

theorem sum_closed (T : Finset Cell) {density : Cell → ℝ} {h r : ℝ}
    (height : 1230 ≤ h) (radius : (0.4949:ℝ)*dyad (h/2) ≤ r)
    (d0 : ∀ x∈T,0 ≤ density x) (d1 : ∀ x∈T,density x ≤ 1)
    (valid : ∀ x∈T,(x.2:ℝ) ≤ 0.1584*h ∧ (x.1:ℝ)+x.2 ≤ 0.55*h) :
    (∑ x∈T,normalizedPrice (2^x.1) (2^x.2) (dyad h) r (density x)) ≤ inverseBudget h := by
  let c₁ : ℝ := (2*sqrt 2*6.27)/(0.4949:ℝ)^(1/2:ℝ)
  let c₂ : ℝ := (4*15.2)/(0.4949:ℝ)^(3/4:ℝ)
  have c₁0 : 0 ≤ c₁ := by unfold c₁; positivity
  have c₂0 : 0 ≤ c₂ := by unfold c₂; positivity
  have rpowRadius : (0.4949:ℝ)*sqrt (dyad h) ≤ r := by
    rw [sqrt_eq_rpow,dyad_rpow,show h*(1/2:ℝ)=h/2 by ring]
    exact radius
  have each (x : Cell) (hx : x∈T) :
      normalizedPrice (2^x.1) (2^x.2) (dyad h) r (density x) ≤
        (c₁*dyad (-h/2))*(density x*dyad ((3/4:ℝ)*x.1+x.2))+
        (c₂*dyad (-(5/8:ℝ)*h))*(density x*dyad ((x.1:ℝ)+x.2)) := by
    have step := normalized_price_le (2^x.1) (2^x.2)
      (by positivity) (by positivity) (dyad_pos h) (by norm_num) (d0 x hx) rpowRadius
    have one := axis_scaling x (a:=3/4) (b:=1) (c:=1/2) (h:=h)
    have two := axis_scaling x (a:=1) (b:=1) (c:=5/8) (h:=h)
    rw [rpow_one,one_mul] at one
    rw [rpow_one,rpow_one,one_mul,one_mul] at two
    apply step.trans_eq
    unfold c₁ c₂
    calc
      _ = (2*sqrt 2*6.27/(0.4949:ℝ)^(1/2:ℝ))*density x*
          (((2^x.1:ℕ):ℝ)^(3/4:ℝ)*((2^x.2:ℕ):ℝ)/(dyad h)^(1/2:ℝ)) +
        (4*15.2/(0.4949:ℝ)^(3/4:ℝ))*density x*
          (((2^x.1:ℕ):ℝ)*((2^x.2:ℕ):ℝ)/(dyad h)^(5/8:ℝ)) := by ring
      _ = _ := by
        rw [one,two]
        simp_rw [sub_eq_add_neg,dyad_add]
        rw [show -((1/2:ℝ)*h) = -h/2 by ring,show -((5/8:ℝ)*h)= -(5/8:ℝ)*h by ring]
        ring
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ)≤1230).trans height
  have b0 : 0 ≤ 0.1584*h := by positivity
  have first := mixed_moment T (a:=3/4) (t:=1/4) (rho:=density) (by norm_num) (by norm_num)
    (fun x hx => (valid x hx).2) (fun x hx => (valid x hx).1) d1
  have second := level_moment T (a:=1) (rho:=density) (by norm_num) b0
    (fun x hx => (valid x hx).2) (fun x hx => (valid x hx).1) d1
  rw [show (3/4+1/4:ℝ)=1 by norm_num] at first
  simp only [one_mul] at first second
  have reduce₁ : dyad (-h/2)*dyad ((3/4:ℝ)*(0.55*h)+(1/4:ℝ)*(0.1584*h)) =
      dyad (-0.0479*h) := by rw [←dyad_add]; congr 1; ring
  have reduce₂ : dyad (-(5/8:ℝ)*h)*dyad (0.55*h) = dyad (-0.075*h) := by
    rw [←dyad_add]; congr 1; ring
  have cap₁ : c₁*PrefixCrossedMomentsAudit.G (3/4)*PrefixCrossedMomentsAudit.G (1/4) ≤ 400 := by
    refine (mul_le_mul (mul_le_mul half_coefficient geometric_threeQuarters (G_pos (by norm_num)).le
      (by norm_num)) halfGeom (G_pos (by norm_num)).le (by norm_num)).trans (by norm_num)
  have cap₂ : c₂*PrefixCrossedMomentsAudit.G 1*(0.1584*h+1) ≤ 256*h := by
    rw [G_one]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right threeQuarters_coefficient_le (by norm_num))
      (by linarith only [height] : (0.1584:ℝ)*h+1≤h) (by positivity) (by norm_num)).trans_eq (by ring)
  calc
    _ ≤ ∑ x∈T,((c₁*dyad (-h/2))*(density x*dyad ((3/4:ℝ)*x.1+x.2))+
        (c₂*dyad (-(5/8:ℝ)*h))*(density x*dyad ((x.1:ℝ)+x.2))) := sum_le_sum each
    _ ≤ (c₁*dyad (-h/2))*(dyad ((3/4:ℝ)*(0.55*h)+(1/4:ℝ)*(0.1584*h))*
          PrefixCrossedMomentsAudit.G (3/4)*PrefixCrossedMomentsAudit.G (1/4))+
        (c₂*dyad (-(5/8:ℝ)*h))*(dyad (0.55*h)*PrefixCrossedMomentsAudit.G 1*(0.1584*h+1)) := by
      simp only [sum_add_distrib,←mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left first (mul_nonneg c₁0 (dyad_pos _).le))
        (mul_le_mul_of_nonneg_left second (mul_nonneg c₂0 (dyad_pos _).le))
    _ = (c₁*PrefixCrossedMomentsAudit.G (3/4)*PrefixCrossedMomentsAudit.G (1/4))*dyad (-0.0479*h)+
        (c₂*PrefixCrossedMomentsAudit.G 1*(0.1584*h+1))*dyad (-0.075*h) := by
      rw [←reduce₁,←reduce₂]
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right cap₁ (dyad_pos _).le)
      (mul_le_mul_of_nonneg_right cap₂ (dyad_pos _).le)

theorem weighted_budget {h : ℝ} (height : 1230 ≤ h) :
    (31/250:ℝ)/0.56*(h*log 2)*fee h*inverseBudget h ≤ 2e-10 := by
  let y := h/1230
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ)≤1230).trans height
  have y0 : 0 ≤ y := by unfold y; positivity
  have L : h*log 2 ≤ 853*y := by
    have hh := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le h0
    unfold y
    linarith only [hh,h0]
  have fee0 : 0 ≤ fee h := by
    have j := comparison_nonneg h
    change 0 ≤ 1.644*(PositiveNarrowPrice.paddedJ h*(2*PositiveNarrowPrice.paddedJ h+1)^2)
    positivity
  have F : fee h ≤ 1300*y^3 :=
    (fee_growth height).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have ray₁ : y^4*dyad (-0.0479*h) ≤ dyad (-0.0479*1230) :=
    FeeWeightedInverse.anchored (by norm_num) height 4 (by linarith only [Real.log_two_gt_d9])
  have ray₂ : y^5*dyad (-0.075*h) ≤ dyad (-0.075*1230) :=
    FeeWeightedInverse.anchored (by norm_num) height 5 (by linarith only [Real.log_two_gt_d9])
  have anchor₁ : dyad (-0.0479*1230) ≤ 1.84e-18 :=
    dyad_bound (-58.917) 1.84e-18 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have anchor₂ : dyad (-0.075*1230) ≤ 2.1e-28 := by
    refine (dyad_order (show -0.075*(1230:ℝ) ≤ -92 by norm_num)).trans ?_
    unfold dyad
    rw [show (-92:ℝ)=((-92:ℤ):ℝ) by norm_num,rpow_intCast]
    norm_num
  have B0 : 0 ≤ inverseBudget h := by
    unfold inverseBudget
    have a := (dyad_pos (-0.0479*h)).le
    have b := (dyad_pos (-0.075*h)).le
    positivity
  let C : ℝ := (31/250)/0.56*853*1300
  calc
    _ ≤ (31/250:ℝ)/0.56*(853*y)*(1300*y^3)*inverseBudget h := by gcongr
    _ = C*(400*(y^4*dyad (-0.0479*h))+(256*1230)*(y^5*dyad (-0.075*h))) := by
      unfold C inverseBudget
      rw [show h=1230*y by unfold y; ring]
      ring
    _ ≤ C*(400*1.84e-18+(256*1230)*2.1e-28) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (ray₁.trans anchor₁) (by norm_num))
        (mul_le_mul_of_nonneg_left (ray₂.trans anchor₂) (by norm_num))) (by unfold C; norm_num)
    _ ≤ _ := by unfold C; norm_num

set_option maxHeartbeats 600000 in
/-- The two inverse terms in the exact signed box decomposition are paid
on the entire occupied ray, including the padded comparison fee. -/
theorem actual_inverse_on_ray {n s : ℕ} {terminal : ℕ → ℤ} {r V : ℝ}
    (height : 1230 ≤ height2 n) (large : 3 ≤ cutoff n) (xp : 0 < reference n)
    (choices : ∀ q∈ordinarySet (reference n),∃ w>0,(terminal q,w)∈law q)
    (radius : (0.4949:ℝ)*dyad (height2 n/2) ≤ r)
    (volume : 0.56 ≤ V*((31/250:ℝ)*logReference n))
    (T : Finset Cell) (covered : T ⊆ OccupiedSupport.boxesAt n s 0.4444 terminal)
    (li : ∀ x∈T,0<x.1) :
    let J := tailFee 1 (comparisonCost (ShiftedTailTransport.comparisonAddressSize n))
    J*(∑ x∈T,(r/2*inversePart (2^(x.1-1)) (2^x.2) (reference n) r (rho n terminal x))*
      actualNorm n terminal x) ≤ 2e-10*(r*V) := by
  intro J
  let h := height2 n
  let X := reference n
  let b (x : Cell) := normalizedPrice (2^x.1) (2^x.2) X r (rho n terminal x)
  have L := PositiveNarrowOccupied.reference_log height
  have Lmin : 846 ≤ logReference n :=
    (show (846:ℝ)≤(PositiveNarrowVector.anchorLowerLog:ℝ) by norm_num [PositiveNarrowVector.anchorLowerLog]).trans L
  have L0 : 0 < logReference n := (by norm_num : (0:ℝ)<846).trans_le Lmin
  have valid (x : Cell) (hx : x∈T) : (x.2:ℝ)≤0.1584*h ∧ (x.1:ℝ)+x.2≤0.55*h := by
    have geom := OccupiedBoxGeometry.box_bounds_at (by linarith only [Lmin] : 1 ≤ logReference n)
      (by norm_num : (0.4444:ℝ)≤0.467) choices (covered hx)
    simpa only [h,show (3*(0.55-0.4444)/2:ℝ)=0.1584 by norm_num] using geom.2
  have Xread : X=dyad h := by
    unfold dyad
    rw [rpow_def_of_pos (by norm_num),mul_comm,height2_log,exp_log xp]
  have rp : 0 < r := (mul_pos (by norm_num) (dyad_pos (h/2))).trans_le radius
  have V0 : 0 ≤ V := by
    have a : 0 < V*((31/250:ℝ)*logReference n) := (show (0:ℝ)<0.56 by norm_num).trans_le volume
    exact (pos_of_mul_pos_left a (by positivity)).le
  have read (x : Cell) (hx : x∈T) :
      r/2*inversePart (2^(x.1-1)) (2^x.2) X r (rho n terminal x) = r*b x := by
    unfold inversePart b normalizedPrice
    dsimp only
    rw [power_axis x.1 (li x hx)]
    ring
  have b0 (x : Cell) : 0 ≤ b x := by
    unfold b
    rw [normalized_price_eq _ _ (by positivity) (by positivity) xp rp]
    have := rho_nonneg n terminal x
    positivity
  have each (x : Cell) (hx : x∈T) :
      (r/2*inversePart (2^(x.1-1)) (2^x.2) X r (rho n terminal x))*actualNorm n terminal x ≤
        (1.644*r)*b x := by
    rw [read x hx]
    exact (mul_le_mul_of_nonneg_left (actualNorm_universal Lmin large (li x hx))
      (mul_nonneg rp.le (b0 x))).trans_eq (by ring)
  have Jread : 1.644*J = fee h := by
    unfold J fee PositiveNarrowPrice.paddedJ ShiftedTailTransport.comparisonAddressSize HeadTailAddresses.addressSize
    rw [height2_log]
  have J0 : 0 ≤ J := by
    have j := comparison_nonneg h
    change 0 ≤ tailFee 1 (comparisonCost (ShiftedTailTransport.comparisonAddressSize n))
    have Jp : 0 ≤ comparisonCost (ShiftedTailTransport.comparisonAddressSize n) := by
      unfold PositiveNarrowPrice.paddedJ ShiftedTailTransport.comparisonAddressSize HeadTailAddresses.addressSize at *
      rw [height2_log] at j
      exact j
    unfold tailFee
    positivity
  have sums : (∑ x∈T,b x) ≤ inverseBudget h := by
    unfold b
    rw [Xread]
    exact sum_closed T height radius (fun x _ => rho_nonneg n terminal x)
      (fun x _ => rho_le_one large) valid
  have volumeFit : 1 ≤ V*((31/250:ℝ)/0.56*(h*log 2)) := by
    rw [height2_log]
    linarith only [volume]
  have B0 : 0 ≤ inverseBudget h := (sum_nonneg fun x _ => b0 x).trans sums
  have credit := weighted_budget height
  change _ ≤ _ at credit
  calc
    _ ≤ J*(∑ x∈T,(1.644*r)*b x) := mul_le_mul_of_nonneg_left (sum_le_sum each) J0
    _ = (fee h*r)*(∑ x∈T,b x) := by rw [←mul_sum,←Jread]; ring
    _ ≤ fee h*r*inverseBudget h := mul_le_mul_of_nonneg_left sums (by rw [←Jread]; positivity)
    _ ≤ (fee h*r*inverseBudget h)*(V*((31/250:ℝ)/0.56*(h*log 2))) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left volumeFit (by rw [←Jread]; positivity :
        0 ≤ fee h*r*inverseBudget h)
    _ = ((31/250:ℝ)/0.56*(h*log 2)*fee h*inverseBudget h)*(r*V) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right credit (mul_nonneg rp.le V0)

/-- The actual signed identity sum now has only the odd diagonal
left to estimate. Both inverse powers use the same real column norm
and the same padded comparison address as the positive part. -/
theorem signed_diagonal_on_ray {n A B s t : ℕ} {terminal : ℕ → ℤ} {V : ℝ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 1230 ≤ height2 n)
    (large : 3 ≤ cutoff n) (xp : 0 < reference n)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n) (wide : 2 ≤ B-A)
    (choices : ∀ q∈ordinarySet (reference n),∃ w>0,(terminal q,w)∈law q)
    (radius : (0.4949:ℝ)*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ))
    (volume : 0.56 ≤ V*((31/250:ℝ)*logReference n))
    (T : Finset Cell) (covered : T ⊆ OccupiedSupport.boxesAt n t 0.4444 terminal)
    (li : ∀ x∈T,0<x.1) (si : ∀ x∈T,4≤x.2) (C : Cell → ShiftedTailTransport.Cuts n false) :
    let r := (halfRadius (B-A):ℝ)
    let J := tailFee 1 (comparisonCost (ShiftedTailTransport.comparisonAddressSize n))
    |∑ x∈T,ShiftedTailTransport.foldGroupOn n A B s 0.4444 terminal (C x) 1
      (ShiftedTailTransport.tailRowsAt n 0.4444 terminal x)
      (ShiftedTailTransport.witnessedTailColsAt n 0.4444 terminal x false)| ≤
      J*(∑ x∈T,(r/2*PositiveNarrowTransport.oddDiagonal (2^(x.1-1)) (2^x.2) r)*actualNorm n terminal x)+
      0.0018250002*(r*V) := by
  intro r J
  let d (x : Cell) := r/2*PositiveNarrowTransport.oddDiagonal (2^(x.1-1)) (2^x.2) r
  let q (x : Cell) := r/2*inversePart (2^(x.1-1)) (2^x.2) (reference n) r (rho n terminal x)
  let N := actualNorm n terminal
  have positive := PositiveNarrowTransport.signed_sum (s:=s) theta height large xp hn ha hab hb wide choices
    radius volume T covered li si C
  have inverses := actual_inverse_on_ray height large xp choices radius volume T covered li
  have exactPrice :
      J*(∑ x∈T,PositiveNarrowTransport.remainderPrice (2^(x.1-1)) (2^x.2)
        (reference n) r (rho n terminal x)*N x) =
      J*(∑ x∈T,d x*N x)+J*(∑ x∈T,q x*N x) := by
    unfold PositiveNarrowTransport.remainderPrice d q
    simp only [mul_add,add_mul,sum_add_distrib]
  dsimp only at positive inverses
  rw [exactPrice] at positive
  refine positive.trans ?_
  change _ ≤ J*(∑ x∈T,d x*N x)+0.0018250002*(r*V)
  have paid : J*(∑ x∈T,q x*N x) ≤ 2e-10*(r*V) := inverses
  linarith only [paid]

#print axioms sum_closed
#print axioms weighted_budget
#print axioms actual_inverse_on_ray
#print axioms signed_diagonal_on_ray

end
end OppermannP2.PositiveNarrowInverse
