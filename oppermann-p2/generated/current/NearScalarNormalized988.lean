import NearScalarQuote988
import NearShellPricing1000
import CompleteSincShellRay

namespace OppermannP2.NearScalarNormalized988

open Finset Real
open TentTailCount (logReference)
open TailHeight (height2 height2_log)
open ScoreSieveWordMasks (comparisonCost)
open HeadTailBoxKernel (tailFee)
open PrefixCrossedMomentsAudit (dyad)
open NearScalarQuote988
open CompactDiagonalArea1077 (root_upper)
open private dyad_add dyad_order dyad_pos from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private clip_coefficient from CompactDiagonalScalar
open private dyad_bound inverse_rpow_bound from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit

noncomputable section

/-- Keep the geometric decay with height after paying the polynomial
factor of the normalized near-diagonal estimate. -/
def nearDecay (h : ℝ) : ℝ := dyad (-(h-988)/50)

theorem nearDecay_nonneg (h : ℝ) : 0 ≤ nearDecay h := (dyad_pos _).le

theorem nearDecay_le_one {h : ℝ} (height : 988 ≤ h) : nearDecay h ≤ 1 := by
  have bound := dyad_order (show -(h-988)/50 ≤ 0 by linarith only [height])
  simpa [nearDecay, dyad] using bound

theorem quote_upper (s : Fin 6) (i : Fin 15) :
    sqrt 2*(sqrt (plainQuote s i : ℝ)+sqrt (markedQuote s i : ℝ))*
      sqrt (collision s i : ℝ)*(clip i : ℝ) ≤ (quote s i : ℝ) := by
  have actual := (Rat.cast_le (K := ℝ)).mpr (quote_certificate s i)
  refine le_trans (b := (rawQuote s i : ℝ)) ?_ actual
  have clip0 : (0 : ℝ) ≤ clip i := by unfold clip; split <;> norm_num
  have a := root_upper (plainQuote s i)
  have b := root_upper (markedQuote s i)
  have c := root_upper (collision s i)
  have two := root_upper 2
  norm_num only [Rat.cast_ofNat] at two
  unfold rawQuote
  push_cast
  refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ c (sqrt_nonneg _) ?_) clip0
  · exact mul_le_mul two (add_le_add a b) (by positivity) ((sqrt_nonneg 2).trans two)
  · exact mul_nonneg ((sqrt_nonneg 2).trans two)
      (add_nonneg ((sqrt_nonneg _).trans a) ((sqrt_nonneg _).trans b))

private theorem dyad_half : dyad (-1/2 : ℝ) ≤ 0.707107 := by
  have square : (dyad (-1/2 : ℝ))^2 = (1/2 : ℝ) := by
    rw [pow_two,← dyad_add,show (-1/2 : ℝ)+(-1/2) = -1 by norm_num]
    unfold dyad
    rw [rpow_neg_one]
    norm_num
  exact (le_of_sq_le_sq (by linarith only [square]) (by norm_num))

theorem shell_weight (s : ℕ) :
    (∑ k ∈ Ico shellEnds[s]! shellEnds[s+1]!, dyad (-(k : ℝ)/2)) ≤ (shellWeight s : ℝ) := by
  unfold shellWeight
  push_cast
  apply sum_le_sum
  intro k _
  have power : dyad (-(k : ℝ)/2) = (dyad (-1/2 : ℝ))^k := by
    unfold dyad
    rw [show -(k : ℝ)/2 = (-1/2 : ℝ)*k by ring,Real.rpow_mul (by norm_num),Real.rpow_natCast]
  rw [power]
  exact pow_le_pow_left₀ (dyad_pos _).le dyad_half _

theorem clip_upper {h a : ℝ} (i : Fin 15) (height : 988 ≤ h)
    (area : a ≤ (areaEnd i : ℝ)*h) : WeightedAreaDiagonal.clipBound a h ≤ (clip i : ℝ) := by
  by_cases last : (i : ℕ) = 14
  · have area14 : a ≤ 0.494*h := by simpa only [last,show (areaEnd 14 : ℝ) = 0.494 by norm_num [areaEnd]] using area
    rw [clip,ite_eq_left last]
    unfold WeightedAreaDiagonal.clipBound
    refine (min_le_right _ _).trans ?_
    have exp : (3/2 : ℝ)*(a-h/2) ≤ -8.892 := by
      linarith only [area14,height]
    have bound : dyad (-8.892 : ℝ) ≤ 0.002105 := by
      exact dyad_bound (-8.892) 0.002105 (by norm_num)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    refine (mul_le_mul clip_coefficient ((dyad_order exp).trans bound)
      (dyad_pos _).le (by norm_num)).trans ?_
    norm_num
  · rw [clip,ite_eq_right last,Rat.cast_one,WeightedAreaDiagonal.clipBound]
    exact min_le_left _ _

theorem collision_scale {h a e ℓ : ℝ} (height : 988 ≤ h)
    (area : a ≤ e*h) (span : ℓ ≤ e) :
    WeightedAreaDiagonal.rootBound (ℓ*h) a h ≤ sqrt (h/988)*
      sqrt (3.8+0.481*min ((e-ℓ)*(988*0.6931471808))
        (2.81+max 0 (e-0.5)*(988*0.6931471808))) := by
  let y := h/988
  let L := (988*0.6931471808 : ℝ)
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0 : ℝ) < 988)).mpr height
  have hp : 0 ≤ h := by linarith only [height]
  have lg : 0 ≤ log (2 : ℝ) := log_nonneg (by norm_num)
  have hi : log (2 : ℝ) ≤ 0.6931471808 := log_two_lt_d9.le
  have logs : h*0.6931471808 = y*L := by unfold y L; ring
  have first : (a-ℓ*h)*log 2 ≤ y*((e-ℓ)*L) := calc
    _ ≤ ((e-ℓ)*h)*log 2 := mul_le_mul_of_nonneg_right (by linarith only [area]) lg
    _ ≤ ((e-ℓ)*h)*0.6931471808 :=
      mul_le_mul_of_nonneg_left hi (mul_nonneg (sub_nonneg.mpr span) hp)
    _ = y*((e-ℓ)*L) := by linear_combination (e-ℓ)*logs
  have m : max 0 (a-h/2) ≤ max 0 (e-0.5)*h := by
    rw [max_mul_of_nonneg _ _ hp,zero_mul]
    exact max_le_max le_rfl (by linarith only [area])
  have second : 2.81+max 0 (a-h/2)*log 2 ≤ y*(2.81+max 0 (e-0.5)*L) := by
    have bound : max 0 (a-h/2)*log 2 ≤ y*(max 0 (e-0.5)*L) := calc
      _ ≤ (max 0 (e-0.5)*h)*log 2 := mul_le_mul_of_nonneg_right m lg
      _ ≤ (max 0 (e-0.5)*h)*0.6931471808 :=
        mul_le_mul_of_nonneg_left hi (by positivity)
      _ = y*(max 0 (e-0.5)*L) := by linear_combination (max 0 (e-0.5))*logs
    nlinarith only [bound,y1]
  have combined := min_le_min first second
  rw [← mul_min_of_nonneg _ _ (zero_le_one.trans y1)] at combined
  unfold WeightedAreaDiagonal.rootBound
  change _ ≤ sqrt y*sqrt (3.8+0.481*min ((e-ℓ)*L) (2.81+max 0 (e-0.5)*L))
  rw [← sqrt_mul (zero_le_one.trans y1)]
  exact sqrt_le_sqrt (by nlinarith only [combined,y1])

theorem normalized_near_with_decay {n : ℕ} (height : 988 ≤ height2 n) :
    let h := height2 n
    ((31/250 : ℝ)/0.56)*logReference n*
      tailFee 1 (comparisonCost (ShiftedTailTransport.comparisonAddressSize n))*
      (0.161*(6.27/8)*sqrt (1/2 : ℝ)*0.4949^(-(1/2) : ℝ)*dyad (-0.029*h))*
      ((h/988)^2*(shellSum : ℝ)) ≤ 0.00908*nearDecay h := by
  intro h
  let y := h/988
  let J := comparisonCost (ShiftedTailTransport.comparisonAddressSize n)
  have h0 : 0 < h := (by norm_num : (0 : ℝ) < 988).trans_le height
  have y0 : 0 ≤ y := by unfold y; positivity
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0 : ℝ) < 988)).mpr height
  have Lbound : logReference n ≤ 684.829415*y := by
    rw [←height2_log]
    have v := mul_le_mul_of_nonneg_left log_two_lt_d9.le h0.le
    unfold y
    linarith only [v,h0]
  have addr : 1 ≤ ShiftedTailTransport.comparisonAddressSize n :=
    (by norm_num : 1 ≤ (1000000 : ℝ)).trans (le_max_right _ _)
  have J0 : 0 ≤ J := by
    unfold J comparisonCost
    have log0 : 0 ≤ log (ShiftedTailTransport.comparisonAddressSize n : ℝ) :=
      log_nonneg addr
    positivity
  have fee : J ≤ 5.441*y := by
    have cap := ShiftedAddresses.padded_cost_growth (n:=n) (anchor:=988*log 2)
      (by positivity) (by
        rw [←height2_log]
        exact mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num)))
      (by linarith only [log_two_lt_d9])
    have ratio : logReference n/(988*log 2) = y := by
      rw [← height2_log]
      unfold y
      field_simp [ne_of_gt (log_pos (by norm_num : (1 : ℝ) < 2))]
      rfl
    rw [ratio] at cap
    simpa only [J,ShiftedAddresses.paddedSize,ShiftedTailTransport.comparisonAddressSize,max_comm] using cap
  have tailBound : tailFee 1 J ≤ (5.441*11.882^2)*y^3 := by
    change J*(2*J+1)^2 ≤ _
    have two := (by linarith only [fee,y1] : 2*J+1 ≤ 11.882*y)
    have both : J*(2*J+1)^2 ≤ (5.441*y)*(11.882*y)^2 := by gcongr
    exact both.trans_eq (by ring)
  have rootCap : sqrt (1/2 : ℝ) ≤ 0.707107 := by
    apply (sqrt_le_left (by norm_num)).mpr
    norm_num
  have radiusCap : (0.4949 : ℝ)^(-(1/2) : ℝ) ≤ 1.421482 := by
    have q := inverse_rpow_bound (x:=0.4949) (u:=1.421482) (m:=1) (n:=2)
      (by norm_num) (by norm_num) (by decide) (by norm_num)
    norm_num only [Nat.cast_one, Nat.cast_ofNat] at q ⊢
    exact q
  have decay := FeeWeightedInverse.anchored (by norm_num : (0 : ℝ) < 988) height 6
    (by norm_num; linarith only [log_two_gt_d9] :
      (6 : ℝ)/988+log 2*(-0.009) ≤ 0)
  have start : dyad (-0.029*988) ≤ 2.370766e-9 := by
    exact dyad_bound (x := -0.029*988) (-28.652) 2.370766e-9 (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have damped : y^6*dyad (-0.029*h) ≤ 2.370766e-9*nearDecay h := by
    calc
      _ = (y^6*dyad (-0.009*h))*dyad (-0.020*h) := by
        rw [mul_assoc, ←dyad_add, show -0.009*h+ -0.020*h = -0.029*h by ring]
      _ ≤ dyad (-0.009*988)*dyad (-0.020*h) :=
        mul_le_mul_of_nonneg_right decay (dyad_pos _).le
      _ = dyad (-0.029*988)*nearDecay h := by
        unfold nearDecay
        rw [←dyad_add, ←dyad_add]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right start (nearDecay_nonneg h)
  have moment : (shellSum : ℝ) ≤ 259.10560 := by
    have r := (Rat.cast_le (K := ℝ)).mpr shell_sum_le
    norm_num at r ⊢
    exact r
  have sum0 : (0 : ℝ) ≤ shellSum := by
    unfold shellSum shellWeight
    push_cast
    exact sum_nonneg (fun s _ => mul_nonneg (sum_nonneg (fun _ _ => by positivity))
      (add_nonneg (mul_nonneg (by norm_num) (sum_nonneg (fun _ _ => quote_nonneg _ _)))
        (quote_nonneg _ _)))
  change ((31/250 : ℝ)/0.56)*logReference n*tailFee 1 J*
      (0.161*(6.27/8)*sqrt (1/2 : ℝ)*0.4949^(-(1/2) : ℝ)*dyad (-0.029*h))*
      (y^2*(shellSum : ℝ)) ≤ _
  calc
    _ ≤ ((31/250 : ℝ)/0.56)*(684.829415*y)*((5.441*11.882^2)*y^3)*
        (0.161*(6.27/8)*0.707107*1.421482*dyad (-0.029*h))*(y^2*259.10560) := by
      have d := (dyad_pos (-0.029*h)).le
      have f : 0 ≤ tailFee 1 J := by change 0 ≤ J*(2*J+1)^2; positivity
      gcongr
    _ = ((31/250 : ℝ)/0.56)*684.829415*(5.441*11.882^2)*
        (0.161*(6.27/8)*0.707107*1.421482)*259.10560*(y^6*dyad (-0.029*h)) := by ring
    _ ≤ ((31/250 : ℝ)/0.56)*684.829415*(5.441*11.882^2)*
        (0.161*(6.27/8)*0.707107*1.421482)*259.10560*(2.370766e-9*nearDecay h) :=
        mul_le_mul_of_nonneg_left damped (by norm_num)
    _ ≤ _ := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (nearDecay_nonneg h)

theorem normalized_near_scalar {n : ℕ} (height : 988 ≤ height2 n) :
    let h := height2 n
    ((31/250 : ℝ)/0.56)*logReference n*
      tailFee 1 (comparisonCost (ShiftedTailTransport.comparisonAddressSize n))*
      (0.161*(6.27/8)*sqrt (1/2 : ℝ)*0.4949^(-(1/2) : ℝ)*dyad (-0.029*h))*
      ((h/988)^2*(shellSum : ℝ)) ≤ 0.00908 := by
  intro h
  exact (normalized_near_with_decay height).trans
    (mul_le_of_le_one_right (by norm_num) (nearDecay_le_one height))

#print axioms quote_upper
#print axioms shell_weight
#print axioms clip_upper
#print axioms collision_scale
#print axioms normalized_near_scalar
#print axioms normalized_near_with_decay

end
end OppermannP2.NearScalarNormalized988
