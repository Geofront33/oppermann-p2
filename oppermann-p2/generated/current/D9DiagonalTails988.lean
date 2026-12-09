import D9NonemptyIdentitySplit
import CompleteComparisonPayment
import D9CompleteDiagonal1077

/-! Anchor the complementary complete diagonal and comparison fee at the
tapered ray threshold. The area summation itself is height-independent. -/
namespace OppermannP2.D9DiagonalTails988

open Finset Real
open LegendreP2.FullScore (Cell)
open TentTailCount (reference logReference cutoff)
open TailHeight (height2 height2_log)
open PrefixCrossedMomentsAudit (dyad G)
open D9NonemptyIdentity1077 (modeColumns)
open D9NonemptyIdentitySplit (boxNorm columns_subset)
open D9SplitFold (nonemptyColumns)
open D9SplitChart (mainBoxes main_boxes_covered)
open CompleteComparisonPayment (comparisonFee fee_growth_at pay_with_log)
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
open D9CompleteDiagonal1077 (sum_by_area)
open private fee_nonneg cost_nonneg from CompleteSincShellRay
open ScoreSieveWordMasks (comparisonCost)
open D9Ray1230Assembly (admissibleTerminal)
open D9Ray1077Assembly (radiusVolume)
open scoped Classical

local notation "b₀" => (0.442:ℝ)

noncomputable section

/-- Actual complete-kernel diagonal for the same split as every low-box term. -/
def diagonal (n : ℕ) (terminal : ℕ → ℤ) (r : ℝ) (k : Cell) : ℝ :=
  boxNorm n b₀ (2^k.1) (nonemptyColumns n b₀ terminal k)*diagonalFactor (2^k.1) (2^k.2) r

def paidDiagonal (n A B : ℕ) (terminal : ℕ → ℤ) : ℝ :=
  comparisonFee n*(halfRadius (B-A):ℝ)*
    ∑ k∈mainBoxes n b₀ terminal,diagonal n terminal (halfRadius (B-A):ℝ) k

def coefficient (h : ℝ) : ℝ :=
  0.161*(6.27/8)*sqrt (1/2:ℝ)*0.4949^(-(1/2):ℝ)*G (1/2)*dyad (-0.029*h)

private theorem coefficient_nonneg (h : ℝ) : 0 ≤ coefficient h := by
  have d := (dyad_pos (-0.029*h)).le
  have g := (G_pos (by norm_num : (0:ℝ)<1/2)).le
  unfold coefficient
  positivity

private theorem box_norm_le {n : ℕ} {terminal : ℕ → ℤ} {k : Cell} (logp : 0 < logReference n)
    (large : 3 ≤ cutoff n) (li : 0 < k.1) :
    boxNorm n b₀ (2^k.1) (nonemptyColumns n b₀ terminal k) ≤ 0.822 := by
  have norm := CompleteSincShellTransport.guarded_two_mode_norm logp large li
    (nonemptyColumns n b₀ terminal k) (columns_subset n b₀ terminal k)
  simpa [boxNorm,modeColumns,add_comm] using norm

private theorem far_root {h a : ℝ} (height : 988 ≤ h) (area : a ≤ 0.55*h) :
    rootBound 0 a h ≤ 4.672*(h/988) := by
  let y := h/988
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ)<988)).mpr height
  have hp : 0 < h := (by norm_num : (0:ℝ)<988).trans_le height
  have m : max 0 (a-h/2) ≤ 0.05*h := max_le (by positivity) (by linarith only [area])
  have p := (mul_le_mul_of_nonneg_right m (log_nonneg (by norm_num))).trans
    (mul_le_mul_of_nonneg_left log_two_lt_d9.le (by positivity : 0 ≤ 0.05*h))
  have yl : y ≤ y^2 := by nlinarith only [mul_nonneg (zero_le_one.trans y1) (sub_nonneg.mpr y1)]
  have rad : 3.8+0.481*min ((a-0)*log 2) (2.81+max 0 (a-h/2)*log 2) ≤ (4.672*y)^2 := by
    have m := min_le_right ((a-0)*log 2) (2.81+max 0 (a-h/2)*log 2)
    unfold y at y1 yl ⊢
    nlinarith only [m,p,y1,yl]
  unfold rootBound
  exact (sqrt_le_sqrt rad).trans_eq (sqrt_sq (by unfold y; positivity))

private theorem shallow_root {h a : ℝ} (height : 988 ≤ h) (area : a ≤ 0.49*h) :
    rootBound 0 a h ≤ 2.27 := by
  have m : max 0 (a-h/2) = 0 := max_eq_left (by linarith only [area,height])
  unfold rootBound
  rw [m,zero_mul,add_zero]
  exact (sqrt_le_iff).2 ⟨by norm_num,by linarith only [min_le_right ((a-0)*log 2) (2.81:ℝ)]⟩

theorem far_area {n : ℕ} {terminal : ℕ → ℤ} {r : ℝ} (T : Finset Cell)
    (height : 988 ≤ height2 n) (large : 3 ≤ cutoff n) (radius : 0.4949*dyad (height2 n/2) ≤ r)
    (li : ∀ k∈T, 0 < k.1)
    (long : ∀ k∈T, (k.1:ℝ) ≤ 0.442*height2 n-16)
    (area : ∀ k∈T, (k.1:ℝ)+k.2 ≤ 0.55*height2 n) :
    (∑ k∈T,diagonal n terminal r k) ≤
      1.644*coefficient (height2 n)*(1.014*(height2 n/988)^2) := by
  let h := height2 n
  let A := T.image (fun k => k.1+k.2)
  let eta (k : Cell) := boxNorm n b₀ (2^k.1) (nonemptyColumns n b₀ terminal k)
  have hp : 0 < h := (by norm_num : (0:ℝ)<988).trans_le height
  have y1 : 1 ≤ h/988 := (one_le_div (by norm_num : (0:ℝ)<988)).mpr height
  have logp : 0 < logReference n := by rw [←height2_log]; positivity
  have aBound (a : ℕ) (ha : a ∈ A) : (a:ℝ) ≤ h/2-3+(0.05*h+3) := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
    push_cast
    linarith only [area k hk]
  have geo := HeadTailDiagonal.sum_clipped A (by norm_num : (0:ℝ)<3/2)
    (by positivity : 0 ≤ 0.05*h+3) aBound
  have g : G (3/2) ≤ 1.54693 := by
    simpa only [PrefixCrossedMomentsAudit.G,dyad,neg_div] using PrefixCrossedConstantsAudit.geometric_three_halves
  have clip : (∑ a∈A,clipBound (a:ℝ) h) ≤ 55.54693*(h/988) := by
    refine ((sum_le_sum (fun (a : ℕ) (_ : a∈A) => far_clip (a:=a) (h:=h))).trans geo).trans ?_
    linarith only [g,y1]
  have full := sum_by_area T radius eta li (fun _ _ => by unfold eta boxNorm; positivity)
    (fun k hk => box_norm_le logp large (li k hk)) long (by positivity : 0 ≤ 4.672*(h/988))
    (fun k hk => far_root height (area k hk)) clip
  have eq : -h/4+(0.442*h-16)/2 = -0.029*h+(-8) := by ring
  have small : dyad (-8:ℝ) = 1/256 := by
    unfold dyad
    rw [show (-8:ℝ)=((-8:ℤ):ℝ) by norm_num,rpow_intCast]
    norm_num
  rw [eq,dyad_add,small] at full
  refine full.trans ?_
  calc
    _ = 1.644*coefficient h*((1/256)*(55.54693*(h/988)*(4.672*(h/988)))) := by unfold coefficient; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (h/988)])
      (mul_nonneg (by norm_num) (coefficient_nonneg h))

theorem shallow_area {n : ℕ} {terminal : ℕ → ℤ} {r : ℝ} (T : Finset Cell)
    (height : 988 ≤ height2 n) (large : 3 ≤ cutoff n) (radius : 0.4949*dyad (height2 n/2) ≤ r)
    (li : ∀ k∈T, 0 < k.1)
    (long : ∀ k∈T, (k.1:ℝ) ≤ 0.442*height2 n)
    (area : ∀ k∈T, (k.1:ℝ)+k.2 ≤ 0.49*height2 n) :
    (∑ k∈T,diagonal n terminal r k) ≤
      1.644*coefficient (height2 n)*0.001157 := by
  let h := height2 n
  let A := T.image (fun k => k.1+k.2)
  let eta (k : Cell) := boxNorm n b₀ (2^k.1) (nonemptyColumns n b₀ terminal k)
  have hp : 0 < h := (by norm_num : (0:ℝ)<988).trans_le height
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
  have dy : dyad (-0.015*h) ≤ 0.0000351 := by
    refine (dyad_order (show -0.015*h ≤ -14.8 by linarith only [height])).trans ?_
    exact dyad_bound (-14.8) 0.0000351 (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have g : G (3/2) ≤ 1.54693 := by
    simpa only [PrefixCrossedMomentsAudit.G,dyad,neg_div] using PrefixCrossedConstantsAudit.geometric_three_halves
  have clip : (∑ a∈A,clipBound (a:ℝ) h) ≤ 9.38*(1.54693*0.0000351) := by
    calc
      _ ≤ ∑ a∈A,9.38*dyad ((3/2:ℝ)*(a:ℝ)+(-(3/2:ℝ)*(h/2))) := sum_le_sum fun a _ => clipPoint a
      _ ≤ 9.38*(G (3/2)*dyad (-0.015*h)) := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left geo (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul g dy (dyad_pos _).le (by norm_num)) (by norm_num)
  have full := sum_by_area T radius eta li (fun _ _ => by unfold eta boxNorm; positivity)
    (fun k hk => box_norm_le logp large (li k hk)) long (by norm_num : (0:ℝ)≤2.27)
    (fun k hk => shallow_root height (area k hk)) clip
  rw [show -h/4+0.442*h/2 = -0.029*h by ring] at full
  refine full.trans ?_
  calc
    _ = 1.644*coefficient h*(9.38*(1.54693*0.0000351)*2.27) := by unfold coefficient; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by norm_num) (mul_nonneg (by norm_num) (coefficient_nonneg h))

theorem normalized_coefficient {n : ℕ} (height : 988 ≤ height2 n) :
    ((31/250:ℝ)/0.56)*logReference n*CompleteSincShellRay.fee n*
      coefficient (height2 n)*(height2 n/988)^2 ≤ 0.0001968 := by
  let h := height2 n
  let y := h/988
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ)≤988).trans height
  have y0 : 0 ≤ y := by unfold y; positivity
  have Lcap : logReference n ≤ 684.829415*y := by
    rw [←height2_log]
    change h*log 2 ≤ _
    have q := mul_le_mul_of_nonneg_right log_two_lt_d9.le h0
    unfold y
    linarith only [q,h0]
  have C0 : 0 ≤ CompleteSincShellRay.fee n := fee_nonneg n
  have F := fee_growth_at (by norm_num) (by norm_num) height
  have root : sqrt (1/2:ℝ) ≤ 0.707106782 := (sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  have radius : (0.4949:ℝ)^(-(1/2):ℝ) ≤ 1.422 := by
    simpa only [Nat.cast_one,Nat.cast_ofNat,neg_div] using
      inverse_rpow_bound (x:=0.4949) (u:=1.422) (m:=1) (n:=2)
        (by norm_num) (by norm_num) (by decide) (by norm_num)
  have half : G (1/2) ≤ 3.41422 := by
    simpa only [PrefixCrossedMomentsAudit.G,dyad,neg_div] using PrefixCrossedConstantsAudit.geometric_half
  have half0 := (G_pos (by norm_num : (0:ℝ)<1/2)).le
  have decay : y^6*dyad (-0.029*h) ≤ dyad (-0.029*988) := by
    apply FeeWeightedInverse.anchored (by norm_num) height
    linarith only [log_two_gt_d9]
  have anchor : dyad (-0.029*988) ≤ 0.000000002371 := by
    rw [show (-0.029:ℝ)*988 = -28.652 by norm_num]
    exact dyad_bound (-28.652) 0.000000002371 (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let K : ℝ := (31/250)/0.56*684.829415*(1.644*5.441*11.882^2)*0.161*(6.27/8)*
    0.707106782*1.422*3.41422
  have part : coefficient h ≤ 0.161*(6.27/8)*0.707106782*1.422*3.41422*dyad (-0.029*h) := by
    unfold coefficient
    have := (dyad_pos (-0.029*h)).le
    gcongr
  calc
    _ ≤ ((31/250:ℝ)/0.56)*(684.829415*y)*((1.644*5.441*11.882^2)*y^3)*
        (0.161*(6.27/8)*0.707106782*1.422*3.41422*dyad (-0.029*h))*y^2 := by
      have := coefficient_nonneg h
      gcongr
    _ = K*(y^6*dyad (-0.029*h)) := by unfold K; ring
    _ ≤ K*0.000000002371 := mul_le_mul_of_nonneg_left (decay.trans anchor) (by unfold K; positivity)
    _ ≤ _ := by unfold K; norm_num


def nearBoxes (n : ℕ) (terminal : ℕ → ℤ) : Finset Cell :=
  (mainBoxes n b₀ terminal).filter fun k =>
    b₀*height2 n-16 < (k.1:ℝ) ∧ 0.49*height2 n ≤ (k.1:ℝ)+k.2

/-- The geometric complement of the near long-axis boxes costs at most
the single normalized tail charge on the whole ray. -/
theorem paid_tails {n : ℕ} {terminal : ℕ → ℤ} {r V : ℝ}
    (height : 988 ≤ height2 n) (large : 3 ≤ cutoff n) (choices : admissibleTerminal n terminal)
    (radius : 0.4949*dyad (height2 n/2) ≤ r) (volume : 0.56 ≤ V*((31/250:ℝ)*logReference n)) :
    comparisonFee n*r*(∑ k ∈ mainBoxes n b₀ terminal \ nearBoxes n terminal,diagonal n terminal r k) ≤
      0.000201*(r*V) := by
  let h := height2 n
  let y := h/988
  let T := mainBoxes n b₀ terminal \ nearBoxes n terminal
  let F := T.filter fun k => (k.1:ℝ) ≤ b₀*h-16
  let S := T.filter fun k => ¬(k.1:ℝ) ≤ b₀*h-16
  let d := diagonal n terminal r
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ)<988)).mpr height
  have y0 : 0 ≤ y := zero_le_one.trans y1
  have hlog : 1 ≤ logReference n := by
    rw [←height2_log]
    have floor := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ)≤2))
    linarith only [floor,log_two_gt_d9]
  have dim (k : Cell) (hk : k∈T) :=
    OccupiedBoxGeometry.box_bounds_at (by linarith only [hlog] : 1 ≤ logReference n)
      (by norm_num : b₀ ≤ 0.467) choices (main_boxes_covered (mem_sdiff.mp hk).1)
  have pos (k : Cell) (hk : k∈T) : 0 < k.1 := by
    have main := (mem_sdiff.mp hk).1
    have span := (mem_filter.mp (mem_filter.mp main).1).2.1
    exact_mod_cast (show (0:ℝ) < (k.1:ℝ) by linarith only [span,height])
  have far := far_area (terminal:=terminal) F height large radius
    (fun k hk => pos k (mem_filter.mp hk).1) (fun k hk => (mem_filter.mp hk).2)
    (fun k hk => (dim k (mem_filter.mp hk).1).2.2)
  have shallow := shallow_area (terminal:=terminal) S height large radius
    (fun k hk => pos k (mem_filter.mp hk).1) (fun k hk => (dim k (mem_filter.mp hk).1).1)
    (fun k hk => by
      have inside := mem_sdiff.mp (mem_filter.mp hk).1
      exact (lt_of_not_ge (fun area =>
        inside.2 (mem_filter.mpr ⟨inside.1,lt_of_not_ge (mem_filter.mp hk).2,area⟩))).le)
  have sumBound : (∑ k∈T,d k) ≤ 1.644*(coefficient h*(1.015157*y^2)) := by
    rw [←sum_filter_add_sum_filter_not T (fun k => (k.1:ℝ) ≤ b₀*h-16) d]
    refine (add_le_add far shallow).trans ?_
    rw [←mul_add, ←mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (coefficient_nonneg h))
    change 1.014*y^2+0.001157 ≤ 1.015157*y^2
    nlinarith only [mul_nonneg (sub_nonneg.mpr y1) (show 0 ≤ y+1 by linarith only [y1])]
  have credit := normalized_coefficient height
  have b0 : 0 ≤ coefficient h*(1.015157*y^2) := by
    have := coefficient_nonneg h
    positivity
  have r0 := (mul_nonneg (by norm_num : (0:ℝ)≤0.4949) (dyad_pos _).le).trans radius
  apply pay_with_log (by linarith only [hlog]) r0 b0 volume sumBound
  calc
    _ = 1.015157*(((31/250:ℝ)/0.56)*logReference n*CompleteSincShellRay.fee n*coefficient h*y^2) := by ring
    _ ≤ 1.015157*0.0001968 := mul_le_mul_of_nonneg_left credit (by norm_num)
    _ ≤ _ := by norm_num

/-- Keep the near-column estimate as a separate argument. -/
theorem paid_with_near {n A B : ℕ} {terminal : ℕ → ℤ} {cap : ℝ}
    (height : 988 ≤ height2 n) (large : 3 ≤ cutoff n) (choices : admissibleTerminal n terminal)
    (radius : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ))
    (volume : 0.56 ≤ Volume.sieveVolume (cutoff n)*((31/250:ℝ)*logReference n))
    (near : comparisonFee n*(halfRadius (B-A):ℝ)*
      (∑ k∈nearBoxes n terminal,diagonal n terminal (halfRadius (B-A):ℝ) k) ≤ cap*radiusVolume n A B) :
    paidDiagonal n A B terminal ≤ (cap+0.000201)*radiusVolume n A B := by
  have cover : nearBoxes n terminal ⊆ mainBoxes n b₀ terminal := filter_subset _ _
  have tails := paid_tails height large choices radius volume
  unfold paidDiagonal
  rw [←sum_sdiff (f := diagonal n terminal (halfRadius (B-A):ℝ)) cover,mul_add,add_mul]
  exact add_le_add tails near |>.trans_eq (by ring)

#print axioms paid_tails
#print axioms paid_with_near

end
end OppermannP2.D9DiagonalTails988
