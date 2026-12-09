import D9CompleteDiagonal1077

/-! Anchor the complementary complete diagonal and comparison fee at the
tapered ray threshold. The area summation itself is height-independent. -/
namespace OppermannP2.D9CompleteDiagonal1027

open Finset Real
open LegendreP2.FullScore (Cell)
open TentTailCount (reference logReference cutoff)
open TailHeight (height2 height2_log)
open PrefixCrossedMomentsAudit (dyad G)
open D9NonemptyIdentity1077 (boxNorm columns modeColumns)
open CompleteSincCorrelation (diagonalFactor)
open SincPhysicalDiagonal (aspect)
open WeightedAreaDiagonal (clipBound rootBound)
open private diag_product from WeightedAreaDiagonal
open private dyad_add dyad_pos dyad_order G_pos from
  OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private geometric_from_top from OppermannP2.Analytic.HeadTail.HeadTailDiagonalAudit
open private clip_coefficient from CompactDiagonalScalar
open private far_clip from CompactDiagonalTail
open private dyad_bound inverse_rpow_bound from
  OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit
open D9CompleteDiagonal1077 (diagonal coefficient coefficient_nonneg box_norm_le sum_by_area)
open private fee_nonneg cost_nonneg from CompleteSincShellRay
open ScoreSieveWordMasks (comparisonCost)
open scoped Classical

noncomputable section

theorem fee_growth {n : ℕ} (height : 1027 ≤ height2 n) :
    CompleteSincShellRay.fee n ≤ (1.644*5.441*11.882^2)*(height2 n/1027)^3 := by
  let y := height2 n/1027
  let J := comparisonCost (ShiftedAddresses.paddedSize n)
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ) < 1027)).2 height
  have j0 : 0 ≤ J := cost_nonneg n
  have jcap := ShiftedAddresses.padded_cost_growth (n:=n) (anchor:=1027*log 2)
    (by positivity) (by rw [←height2_log]; gcongr) (by linarith only [log_two_lt_d9])
  have divLog : logReference n/(1027*log 2)=y := by
    rw [←height2_log]
    unfold y
    field_simp [ne_of_gt (log_pos (by norm_num : (1:ℝ) < 2))]
  rw [divLog] at jcap
  change J ≤ 5.441*y at jcap
  have inner : 2*J+1 ≤ 11.882*y := by linarith only [jcap,y1]
  change 1.644*(J*(2*J+1)^2) ≤ _
  calc
    _ ≤ 1.644*((5.441*y)*(11.882*y)^2) := by gcongr
    _ = _ := by unfold y; ring

private theorem far_root {h a : ℝ} (height : 1027 ≤ h) (area : a ≤ 0.55*h) :
    rootBound 0 a h ≤ 4.72*(h/1027) := by
  let y := h/1027
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ)<1027)).mpr height
  have hp : 0 < h := (by norm_num : (0:ℝ)<1027).trans_le height
  have m : max 0 (a-h/2) ≤ 0.05*h := max_le (by positivity) (by linarith only [area])
  have p := (mul_le_mul_of_nonneg_right m (log_nonneg (by norm_num))).trans
    (mul_le_mul_of_nonneg_left log_two_lt_d9.le (by positivity : 0 ≤ 0.05*h))
  have yl : y ≤ y^2 := by nlinarith only [mul_nonneg (zero_le_one.trans y1) (sub_nonneg.mpr y1)]
  have rad : 3.8+0.481*min ((a-0)*log 2) (2.81+max 0 (a-h/2)*log 2) ≤ (4.72*y)^2 := by
    have m := min_le_right ((a-0)*log 2) (2.81+max 0 (a-h/2)*log 2)
    unfold y at y1 yl ⊢
    nlinarith only [m,p,y1,yl]
  unfold rootBound
  exact (sqrt_le_sqrt rad).trans_eq (sqrt_sq (by unfold y; positivity))

private theorem shallow_root {h a : ℝ} (height : 1027 ≤ h) (area : a ≤ 0.49*h) :
    rootBound 0 a h ≤ 2.27 := by
  have m : max 0 (a-h/2) = 0 := max_eq_left (by linarith only [area,height])
  unfold rootBound
  rw [m,zero_mul,add_zero]
  exact (sqrt_le_iff).2 ⟨by norm_num,by linarith only [min_le_right ((a-0)*log 2) (2.81:ℝ)]⟩

theorem far_area {n : ℕ} {terminal : ℕ → ℤ} {r : ℝ} (T : Finset Cell)
    (height : 1027 ≤ height2 n) (large : 3 ≤ cutoff n) (radius : 0.4949*dyad (height2 n/2) ≤ r)
    (li : ∀ k∈T, 0 < k.1)
    (long : ∀ k∈T, (k.1:ℝ) ≤ 0.4444*height2 n-16)
    (area : ∀ k∈T, (k.1:ℝ)+k.2 ≤ 0.55*height2 n) :
    (∑ k∈T,diagonal n terminal r k) ≤
      1.644*coefficient (height2 n)*(1.05*(height2 n/1027)^2) := by
  let h := height2 n
  let A := T.image (fun k => k.1+k.2)
  let eta (k : Cell) := boxNorm n (2^k.1) (columns n terminal k)
  have hp : 0 < h := (by norm_num : (0:ℝ)<1027).trans_le height
  have y1 : 1 ≤ h/1027 := (one_le_div (by norm_num : (0:ℝ)<1027)).mpr height
  have logp : 0 < logReference n := by rw [←height2_log]; positivity
  have aBound (a : ℕ) (ha : a ∈ A) : (a:ℝ) ≤ h/2-3+(0.05*h+3) := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
    push_cast
    linarith only [area k hk]
  have geo := HeadTailDiagonal.sum_clipped A (by norm_num : (0:ℝ)<3/2)
    (by positivity : 0 ≤ 0.05*h+3) aBound
  have g : G (3/2) ≤ 1.54693 := by
    simpa only [PrefixCrossedMomentsAudit.G,dyad,neg_div] using PrefixCrossedConstantsAudit.geometric_three_halves
  have clip : (∑ a∈A,clipBound (a:ℝ) h) ≤ 56.89693*(h/1027) := by
    refine ((sum_le_sum (fun (a : ℕ) (_ : a∈A) => far_clip (a:=a) (h:=h))).trans geo).trans ?_
    linarith only [g,y1]
  have full := sum_by_area T radius eta li (fun _ _ => by unfold eta boxNorm; positivity)
    (fun k hk => box_norm_le logp large (li k hk)) long (by positivity : 0 ≤ 4.72*(h/1027))
    (fun k hk => far_root height (area k hk)) clip
  have eq : -h/4+(0.4444*h-16)/2 = -0.0278*h+(-8) := by ring
  have small : dyad (-8:ℝ) = 1/256 := by
    unfold dyad
    rw [show (-8:ℝ)=((-8:ℤ):ℝ) by norm_num,rpow_intCast]
    norm_num
  rw [eq,dyad_add,small] at full
  refine full.trans ?_
  calc
    _ = 1.644*coefficient h*((1/256)*(56.89693*(h/1027)*(4.72*(h/1027)))) := by unfold coefficient; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (h/1027)])
      (mul_nonneg (by norm_num) (coefficient_nonneg h))

theorem shallow_area {n : ℕ} {terminal : ℕ → ℤ} {r : ℝ} (T : Finset Cell)
    (height : 1027 ≤ height2 n) (large : 3 ≤ cutoff n) (radius : 0.4949*dyad (height2 n/2) ≤ r)
    (li : ∀ k∈T, 0 < k.1)
    (long : ∀ k∈T, (k.1:ℝ) ≤ 0.4444*height2 n)
    (area : ∀ k∈T, (k.1:ℝ)+k.2 ≤ 0.49*height2 n) :
    (∑ k∈T,diagonal n terminal r k) ≤
      1.644*coefficient (height2 n)*0.00077 := by
  let h := height2 n
  let A := T.image (fun k => k.1+k.2)
  let eta (k : Cell) := boxNorm n (2^k.1) (columns n terminal k)
  have hp : 0 < h := (by norm_num : (0:ℝ)<1027).trans_le height
  have logp : 0 < logReference n := by rw [←height2_log]; positivity
  have aTop (a : ℕ) (ha : a ∈ A) : (3/2:ℝ)*(a:ℝ)+(-(3/2:ℝ)*(h/2)) ≤ -0.015*h := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
    push_cast
    linarith only [area k hk]
  have geo := geometric_from_top A (by norm_num : (0:ℝ)<3/2) aTop
  have clipPoint (a : ℕ) : clipBound (a:ℝ) h ≤ 9.38*dyad ((3/2:ℝ)*(a:ℝ)+(-(3/2:ℝ)*(h/2))) := by
    unfold clipBound
    rw [show (3/2:ℝ)*(a:ℝ)+(-(3/2:ℝ)*(h/2))=(3/2:ℝ)*((a:ℝ)-h/2) by ring]
    exact (min_le_right ..).trans (mul_le_mul_of_nonneg_right clip_coefficient (dyad_pos _).le)
  have dy : dyad (-0.015*h) ≤ 0.0000231 := by
    refine (dyad_order (show -0.015*h ≤ -15.405 by linarith only [height])).trans ?_
    exact dyad_bound (-15.405) 0.0000231 (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have g : G (3/2) ≤ 1.54693 := by
    simpa only [PrefixCrossedMomentsAudit.G,dyad,neg_div] using PrefixCrossedConstantsAudit.geometric_three_halves
  have clip : (∑ a∈A,clipBound (a:ℝ) h) ≤ 9.38*(1.54693*0.0000231) := by
    calc
      _ ≤ ∑ a∈A,9.38*dyad ((3/2:ℝ)*(a:ℝ)+(-(3/2:ℝ)*(h/2))) := sum_le_sum fun a _ => clipPoint a
      _ ≤ 9.38*(G (3/2)*dyad (-0.015*h)) := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left geo (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul g dy (dyad_pos _).le (by norm_num)) (by norm_num)
  have full := sum_by_area T radius eta li (fun _ _ => by unfold eta boxNorm; positivity)
    (fun k hk => box_norm_le logp large (li k hk)) long (by norm_num : (0:ℝ)≤2.27)
    (fun k hk => shallow_root height (area k hk)) clip
  rw [show -h/4+0.4444*h/2 = -0.0278*h by ring] at full
  refine full.trans ?_
  calc
    _ = 1.644*coefficient h*(9.38*(1.54693*0.0000231)*2.27) := by unfold coefficient; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by norm_num) (mul_nonneg (by norm_num) (coefficient_nonneg h))

theorem normalized_coefficient {n : ℕ} (height : 1027 ≤ height2 n) :
    ((31/250:ℝ)/0.56)*logReference n*CompleteSincShellRay.fee n*
      coefficient (height2 n)*(height2 n/1027)^2 ≤ 0.00021934 := by
  let h := height2 n
  let y := h/1027
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ)≤1027).trans height
  have y0 : 0 ≤ y := by unfold y; positivity
  have Lcap : logReference n ≤ 711.86216*y := by
    rw [←height2_log]
    change h*log 2 ≤ _
    have q := mul_le_mul_of_nonneg_right log_two_lt_d9.le h0
    unfold y
    linarith only [q,h0]
  have C0 : 0 ≤ CompleteSincShellRay.fee n := fee_nonneg n
  have F := fee_growth height
  have root : sqrt (1/2:ℝ) ≤ 0.707106782 := (sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  have radius : (0.4949:ℝ)^(-(1/2):ℝ) ≤ 1.422 := by
    simpa only [Nat.cast_one,Nat.cast_ofNat,neg_div] using
      inverse_rpow_bound (x:=0.4949) (u:=1.422) (m:=1) (n:=2)
        (by norm_num) (by norm_num) (by decide) (by norm_num)
  have half : G (1/2) ≤ 3.41422 := by
    simpa only [PrefixCrossedMomentsAudit.G,dyad,neg_div] using PrefixCrossedConstantsAudit.geometric_half
  have half0 := (G_pos (by norm_num : (0:ℝ)<1/2)).le
  have decay : y^6*dyad (-0.0278*h) ≤ dyad (-0.0278*1027) := by
    apply FeeWeightedInverse.anchored (by norm_num) height
    linarith only [log_two_gt_d9]
  have anchor : dyad (-0.0278*1027) ≤ 0.0000000025435 := by
    rw [show (-0.0278:ℝ)*1027 = -28.5506 by norm_num]
    exact dyad_bound (-28.5506) 0.0000000025435 (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let K : ℝ := (31/250)/0.56*711.86216*(1.644*5.441*11.882^2)*0.161*(6.27/8)*
    0.707106782*1.422*3.41422
  have part : coefficient h ≤ 0.161*(6.27/8)*0.707106782*1.422*3.41422*dyad (-0.0278*h) := by
    unfold coefficient
    have := (dyad_pos (-0.0278*h)).le
    gcongr
  calc
    _ ≤ ((31/250:ℝ)/0.56)*(711.86216*y)*((1.644*5.441*11.882^2)*y^3)*
        (0.161*(6.27/8)*0.707106782*1.422*3.41422*dyad (-0.0278*h))*y^2 := by
      have := coefficient_nonneg h
      gcongr
    _ = K*(y^6*dyad (-0.0278*h)) := by unfold K; ring
    _ ≤ K*0.0000000025435 := mul_le_mul_of_nonneg_left (decay.trans anchor) (by unfold K; positivity)
    _ ≤ _ := by unfold K; norm_num

#print axioms far_area
#print axioms shallow_area
#print axioms normalized_coefficient

end
end OppermannP2.D9CompleteDiagonal1027
