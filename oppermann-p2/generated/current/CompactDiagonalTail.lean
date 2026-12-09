import CompactDiagonalRay
import Batteries.Tactic.OpenPrivate

/-! Geometric tails of the occupied odd diagonal.
These use only the half-window geometry and the unconditional odd norm. -/

namespace OppermannP2.CompactDiagonalTail

open Finset Real TentTailCount
open LegendreP2.FullScore (Cell)
open TailHeight (height2 height2_log)
open EulerScoreLaw (law)
open ScoreSievePhysicalAxes (ordinarySet)
open ScoreSieveWordMasks (comparisonCost)
open HeadTailBoxKernel (tailFee)
open PositiveNarrowTransport (actualNorm oddDiagonal)
open PrefixCrossedMomentsAudit (dyad G)
open WeightedAreaDiagonal (price clipBound rootBound)
open CompactDiagonalScalar (leftLong)
open private normalizedEnergy energy_nonneg energy_read exact_price from CompactDiagonalRay
open private clip_coefficient from CompactDiagonalScalar
open private dyad_pos dyad_order dyad_add G_pos from
  OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private geometric_from_top from
  OppermannP2.Analytic.HeadTail.HeadTailDiagonalAudit
open private dyad_bound inverse_rpow_bound from
  OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit
open private fee_growth comparison_nonneg from PositiveNarrowPrice

noncomputable section
open scoped Classical

def factor (h r : ℝ) : ℝ :=
  r*(6.27/8)*sqrt (1/2:ℝ)*0.4949^(-(1/2):ℝ)*G (1/2)*dyad (-0.0278*h)

private theorem factor_nonneg {h r : ℝ} (r0 : 0 ≤ r) : 0 ≤ factor h r := by
  unfold factor
  have := (G_pos (by norm_num : (0:ℝ)<1/2)).le
  have := (dyad_pos (-0.0278*h)).le
  positivity

private theorem clip_nonneg (a h : ℝ) : 0 ≤ clipBound a h :=
  le_min zero_le_one (mul_nonneg (by positivity) (dyad_pos _).le)

private theorem uniform_area_sum {n : ℕ} {terminal : ℕ → ℤ} {r long R C : ℝ}
    (height : 1230 ≤ height2 n) (large : 3 ≤ cutoff n)
    (rad : 0.4949*dyad (height2 n/2) ≤ r)
    (T : Finset Cell) (li : ∀ k∈T,0<k.1)
    (kLong : ∀ k∈T,(k.1:ℝ) ≤ long) (R0 : 0 ≤ R)
    (root : ∀ k∈T,rootBound 0 ((k.1:ℝ)+k.2) (height2 n) ≤ R)
    (clipped : (∑ a∈T.image (fun k => (k.1+k.2:ℕ)),clipBound (a:ℝ) (height2 n)) ≤ C) :
    let h := height2 n
    (∑ k∈T,price (2^(k.1-1)) (2^k.2) r (normalizedEnergy n terminal k)) ≤
      r*(6.27/8)*sqrt (1/2:ℝ)*0.4949^(-(1/2):ℝ)*G (1/2)*dyad (-h/4+long/2)*(C*R) := by
  intro h
  let w (a : ℕ) := clipBound (a:ℝ) h
  let B := r*ShiftedIdentityMoments.diagonalFactor 0.4949 h*sqrt (1/2:ℝ)
  have rp := (mul_pos (by norm_num : (0:ℝ)<0.4949) (dyad_pos (h/2))).trans_le rad
  have B0 : 0 ≤ B := by
    unfold B ShiftedIdentityMoments.diagonalFactor
    have := (dyad_pos (-h/4)).le
    positivity
  have big : 846 ≤ logReference n := by
    linarith only [CompactDiagonalOccupied.height_floor height]
  have point (k : Cell) (hk : k∈T) :
      price (2^(k.1-1)) (2^k.2) r (normalizedEnergy n terminal k) ≤
        B*(dyad ((k.1:ℝ)/2)*w (k.1+k.2))*R := by
    refine (WeightedAreaDiagonal.price_le k (li k hk) rad (energy_nonneg n terminal k)
      (Nat.cast_nonneg _)).trans ?_
    rw [energy_read]
    simp only [w,Nat.cast_add]
    have norm : actualNorm n terminal k/1.644 ≤ 1 :=
      (div_le_iff₀ (by norm_num : (0:ℝ)<1.644)).mpr
        (by simpa using PositiveNarrowTransport.actualNorm_universal big large (li k hk))
    have norm0 := div_nonneg (PositiveNarrowTransport.actualNorm_nonneg n terminal k)
      (by norm_num : (0:ℝ)≤1.644)
    have ww := clip_nonneg ((k.1:ℝ)+k.2) h
    have rr := sqrt_nonneg (3.8+0.481*min (((k.1:ℝ)+k.2-0)*log 2)
      (2.81+max 0 ((k.1:ℝ)+k.2-h/2)*log 2))
    have dd := (dyad_pos ((k.1:ℝ)/2)).le
    calc
      _ ≤ B*(dyad ((k.1:ℝ)/2)*1*clipBound ((k.1:ℝ)+k.2) h*R) := by
        change B*(_*_*_*_) ≤ _
        have cut := root k hk
        have rz : 0 ≤ rootBound 0 ((k.1:ℝ)+k.2) h := rr
        gcongr
      _ = _ := by ring
  have sum := MonotoneAreaSum.sum_weighted_area_image T kLong w
    (fun a => clip_nonneg a h)
  have G0 := (G_pos (by norm_num : (0:ℝ)<1/2)).le
  calc
    _ ≤ ∑ k∈T,B*(dyad ((k.1:ℝ)/2)*w (k.1+k.2))*R := sum_le_sum point
    _ = B*(∑ k∈T,dyad ((k.1:ℝ)/2)*w (k.1+k.2))*R := by rw [mul_sum,sum_mul]
    _ ≤ B*(G (1/2)*dyad (long/2)*C)*R := by
      have core := sum.trans (mul_le_mul_of_nonneg_left clipped (mul_nonneg G0 (dyad_pos _).le))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left core B0) R0
    _ = _ := by unfold B ShiftedIdentityMoments.diagonalFactor; rw [dyad_add]; ring

private theorem far_root {a h : ℝ} (height : 1230 ≤ h) (area : a ≤ 0.55*h) :
    rootBound 0 a h ≤ 5.07*(h/1230) := by
  let y := h/1230
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ)<1230)).mpr height
  have hp : 0 < h := (by norm_num : (0:ℝ)<1230).trans_le height
  have m : max 0 (a-h/2) ≤ 0.05*h := max_le (by positivity) (by linarith only [area])
  have p := (mul_le_mul_of_nonneg_right m (log_nonneg (by norm_num))).trans
    (mul_le_mul_of_nonneg_left log_two_lt_d9.le (by positivity : 0 ≤ 0.05*h))
  have yl : y ≤ y^2 := by nlinarith only [mul_nonneg (zero_le_one.trans y1) (sub_nonneg.mpr y1)]
  have rad : 3.8+0.481*min ((a-0)*log 2) (2.81+max 0 (a-h/2)*log 2) ≤ (5.07*y)^2 := by
    have m := min_le_right ((a-0)*log 2) (2.81+max 0 (a-h/2)*log 2)
    unfold y at y1 yl ⊢
    nlinarith only [m,p,y1,yl]
  unfold rootBound
  exact (sqrt_le_sqrt rad).trans_eq (sqrt_sq (by unfold y; positivity))

private theorem small_root {a h : ℝ} (height : 1230 ≤ h) (area : a ≤ 0.49*h) :
    rootBound 0 a h ≤ 2.27 := by
  have hp : 0 < h := (by norm_num : (0:ℝ)<1230).trans_le height
  have m : max 0 (a-h/2) = 0 := max_eq_left (by linarith only [area,hp])
  unfold rootBound
  rw [m,zero_mul,add_zero]
  apply (sqrt_le_iff).2
  exact ⟨by norm_num,by linarith only [min_le_right ((a-0)*log 2) (2.81:ℝ)]⟩

private theorem far_clip {a h : ℝ} :
    clipBound a h ≤ min 1 (dyad ((3/2:ℝ)*(a-(h/2-3)))) := by
  unfold clipBound
  apply min_le_min_left
  have sixteen : dyad (4:ℝ) = 16 := by unfold dyad; norm_num [←rpow_natCast]
  have c : ((11/5:ℝ)/0.4949)^(3/2:ℝ) ≤ dyad (4.5:ℝ) :=
    clip_coefficient.trans ((by rw [sixteen]; norm_num : (9.38:ℝ) ≤ dyad 4).trans (dyad_order (by norm_num)))
  exact (mul_le_mul_of_nonneg_right c (dyad_pos _).le).trans_eq (by rw [←dyad_add]; congr 1; ring)

private theorem far_sum {n : ℕ} {terminal : ℕ → ℤ} {r : ℝ}
    (height : 1230 ≤ height2 n) (large : 3 ≤ cutoff n)
    (rad : 0.4949*dyad (height2 n/2) ≤ r)
    (T : Finset Cell) (li : ∀ k∈T,0<k.1)
    (long : ∀ k∈T,(k.1:ℝ) ≤ 0.4444*height2 n-16)
    (area : ∀ k∈T,(k.1:ℝ)+k.2 ≤ 0.55*height2 n) :
    let h := height2 n
    (∑ k∈T,price (2^(k.1-1)) (2^k.2) r (normalizedEnergy n terminal k)) ≤
      factor h r*(1.328*(h/1230)^2) := by
  intro h
  let A := T.image fun k => k.1+k.2
  have hp : 0 < h := (by norm_num : (0:ℝ)<1230).trans_le height
  have y1 : 1 ≤ h/1230 := (one_le_div (by norm_num : (0:ℝ)<1230)).mpr height
  have aTop (a : ℕ) (ha : a∈A) : (a:ℝ) ≤ 0.55*h := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
    simpa only [Nat.cast_add] using area k hk
  have aBound (a : ℕ) (ha : a∈A) : (a:ℝ) ≤ h/2-3+(0.05*h+3) := by
    linarith only [aTop a ha]
  have geo := HeadTailDiagonal.sum_clipped A (by norm_num : (0:ℝ)<3/2)
    (by positivity : 0 ≤ 0.05*h+3) aBound
  have g : G (3/2) ≤ 1.54693 := by
    simpa only [PrefixCrossedMomentsAudit.G,dyad,neg_div] using PrefixCrossedConstantsAudit.geometric_three_halves
  have clip : (∑ a∈A,clipBound (a:ℝ) h) ≤ 67.04693*(h/1230) := by
    refine ((sum_le_sum (fun (a : ℕ) (_ : a∈A) => far_clip (a:=a) (h:=h))).trans geo).trans ?_
    linarith only [g,y1]
  have full := uniform_area_sum (terminal:=terminal) height large rad T li long (by positivity : 0 ≤ 5.07*(h/1230))
    (fun k hk => far_root height (area k hk)) clip
  dsimp only at full
  have eq : -h/4+(0.4444*h-16)/2 = -0.0278*h+(-8) := by ring
  have small : dyad (-8:ℝ) = 1/256 := by
    unfold dyad
    rw [show (-8:ℝ)=((-8:ℤ):ℝ) by norm_num,rpow_intCast]
    norm_num
  rw [eq,dyad_add,small] at full
  have p : 0 ≤ r := ((mul_pos (by norm_num : (0:ℝ)<0.4949) (dyad_pos (h/2))).trans_le rad).le
  refine full.trans ?_
  calc
    _ = factor h r*((1/256)*(67.04693*(h/1230)*(5.07*(h/1230)))) := by unfold factor; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (h/1230)]) (factor_nonneg p)

private theorem small_sum {n : ℕ} {terminal : ℕ → ℤ} {r : ℝ}
    (height : 1230 ≤ height2 n) (large : 3 ≤ cutoff n)
    (rad : 0.4949*dyad (height2 n/2) ≤ r)
    (T : Finset Cell) (li : ∀ k∈T,0<k.1)
    (long : ∀ k∈T,(k.1:ℝ) ≤ 0.4444*height2 n)
    (area : ∀ k∈T,(k.1:ℝ)+k.2 ≤ 0.49*height2 n) :
    let h := height2 n
    (∑ k∈T,price (2^(k.1-1)) (2^k.2) r (normalizedEnergy n terminal k)) ≤
      factor h r*0.000093 := by
  intro h
  let A := T.image fun k => k.1+k.2
  have aTop (a : ℕ) (ha : a∈A) : (3/2:ℝ)*(a:ℝ)+(-(3/2:ℝ)*(h/2)) ≤ -0.015*h := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
    have u := area k hk
    push_cast
    linarith only [u]
  have geo := geometric_from_top A (by norm_num : (0:ℝ)<3/2) aTop
  have clipPoint (a : ℕ) : clipBound (a:ℝ) h ≤
      9.38*dyad ((3/2:ℝ)*(a:ℝ)+(-(3/2:ℝ)*(h/2))) := by
    unfold clipBound
    rw [show (3/2:ℝ)*(a:ℝ)+(-(3/2:ℝ)*(h/2))=(3/2:ℝ)*((a:ℝ)-h/2) by ring]
    exact (min_le_right ..).trans (mul_le_mul_of_nonneg_right clip_coefficient (dyad_pos _).le)
  have p : dyad (-0.015*h) ≤ 0.000002793 := by
    refine (dyad_order (show -0.015*h ≤ -18.45 by linarith only [height])).trans ?_
    exact dyad_bound (-18.45) 0.000002793 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have g : G (3/2) ≤ 1.54693 := by
    simpa only [PrefixCrossedMomentsAudit.G,dyad,neg_div] using PrefixCrossedConstantsAudit.geometric_three_halves
  have clip : (∑ a∈A,clipBound (a:ℝ) h) ≤ 9.38*(1.54693*0.000002793) := by
    calc
      _ ≤ ∑ a∈A,9.38*dyad ((3/2:ℝ)*(a:ℝ)+(-(3/2:ℝ)*(h/2))) := sum_le_sum fun a _ => clipPoint a
      _ ≤ 9.38*(G (3/2)*dyad (-0.015*h)) := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left geo (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul g p (dyad_pos _).le (by norm_num)) (by norm_num)
  have full := uniform_area_sum (terminal:=terminal) height large rad T li long (by norm_num : (0:ℝ)≤2.27)
    (fun k hk => small_root height (area k hk)) clip
  dsimp only at full
  have eq : -h/4+0.4444*h/2 = -0.0278*h := by ring
  rw [eq] at full
  have p0 : 0 ≤ r := ((mul_pos (by norm_num : (0:ℝ)<0.4949) (dyad_pos (h/2))).trans_le rad).le
  exact full.trans (mul_le_mul_of_nonneg_left (by norm_num) (factor_nonneg p0))

#print axioms far_sum
#print axioms small_sum

private theorem normalized_total {n : ℕ} {terminal : ℕ → ℤ} {r : ℝ}
    (height : 1230 ≤ height2 n) (large : 3 ≤ cutoff n)
    (rad : 0.4949*dyad (height2 n/2) ≤ r)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (T : Finset Cell) (li : ∀ k∈T,0<k.1)
    (long : ∀ k∈T,(k.1:ℝ) ≤ 0.4444*height2 n)
    (area : ∀ k∈T,(k.1:ℝ)+k.2 ≤ 0.55*height2 n) :
    let h := height2 n
    (∑ k∈T,price (2^(k.1-1)) (2^k.2) r (normalizedEnergy n terminal k)) ≤
      factor h r*(74.529*(h/1230)^2) := by
  intro h
  let outside (k : Cell) : Prop := (k.1:ℝ) < (leftLong:ℝ)*h
  let thin (k : Cell) : Prop := (k.1:ℝ)+k.2 < 0.49*h
  let F := T.filter outside
  let I := T.filter (fun k => ¬outside k)
  let L := I.filter thin
  let N := I.filter (fun k => ¬thin k)
  let p (k : Cell) := price (2^(k.1-1)) (2^k.2) r (normalizedEnergy n terminal k)
  have hp : 0 < h := (by norm_num : (0:ℝ)<1230).trans_le height
  have y1 : 1 ≤ h/1230 := (one_le_div (by norm_num : (0:ℝ)<1230)).mpr height
  have r0 : 0 ≤ r := ((mul_pos (by norm_num : (0:ℝ)<0.4949) (dyad_pos (h/2))).trans_le rad).le
  have far (k : Cell) (hk : k∈F) : (k.1:ℝ) ≤ 0.4444*h-16 := by
    have cap := (mem_filter.mp hk).2
    dsimp only [outside] at cap
    have eq : (leftLong:ℝ)*h = 0.4444*h-(16/1230)*h := by norm_num [leftLong]; ring
    rw [eq] at cap
    linarith only [cap,height]
  have f := far_sum (terminal:=terminal) height large rad F (fun k hk => li k (mem_filter.mp hk).1)
    far (fun k hk => area k (mem_filter.mp hk).1)
  have l := small_sum (terminal:=terminal) height large rad L
    (fun k hk => li k (mem_filter.mp (mem_filter.mp hk).1).1)
    (fun k hk => long k (mem_filter.mp (mem_filter.mp hk).1).1)
    (fun k hk => ((mem_filter.mp hk).2 : thin k).le)
  have z := CompactDiagonalRay.near_sum height large rad choices N
    (fun k hk => li k (mem_filter.mp (mem_filter.mp hk).1).1)
    (fun k hk => ⟨le_of_not_gt (mem_filter.mp (mem_filter.mp hk).1).2,
      long k (mem_filter.mp (mem_filter.mp hk).1).1⟩)
    (fun k hk => ⟨by push_cast; exact le_of_not_gt (mem_filter.mp hk).2,
      by push_cast; exact area k (mem_filter.mp (mem_filter.mp hk).1).1⟩)
  change (∑ k∈N,p k) ≤ factor h r*(73.2*(h/1230)^2) at z
  change (∑ k∈T,p k) ≤ _
  rw [←sum_filter_add_sum_filter_not T outside p]
  change (∑ k∈F,p k)+(∑ k∈I,p k) ≤ _
  rw [←sum_filter_add_sum_filter_not I thin p]
  change (∑ k∈F,p k)+((∑ k∈L,p k)+(∑ k∈N,p k)) ≤ _
  refine (add_le_add f (add_le_add l z)).trans ?_
  rw [←mul_add,←mul_add]
  apply mul_le_mul_of_nonneg_left _ (factor_nonneg r0)
  nlinarith only [y1,mul_nonneg (zero_le_one.trans y1) (sub_nonneg.mpr y1)]

private theorem final_scalar {h : ℝ} (height : 1230 ≤ h) :
    (31/250:ℝ)/0.56*(h*log 2)*PositiveNarrowPrice.fee h*
      (factor h 1*(74.529*(h/1230)^2)) ≤ 0.002435*dyad (-0.01*(h-1230)) := by
  let y := h/1230
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ)≤1230).trans height
  have y0 : 0 ≤ y := by unfold y; positivity
  have L : h*log 2 ≤ 852.572*y := by
    have hh := mul_le_mul_of_nonneg_left log_two_lt_d9.le h0
    unfold y
    linarith only [hh,h0]
  have J := fee_growth height
  have J0 : 0 ≤ PositiveNarrowPrice.fee h := by
    have := comparison_nonneg h
    change 0 ≤ 1.644*(PositiveNarrowPrice.paddedJ h*(2*PositiveNarrowPrice.paddedJ h+1)^2)
    positivity
  have radius : (0.4949:ℝ)^(-(1/2):ℝ) ≤ 1.4215 := by
    simpa only [Nat.cast_one,Nat.cast_ofNat,neg_div] using inverse_rpow_bound (x:=0.4949) (u:=1.4215) (m:=1) (n:=2)
      (by norm_num) (by norm_num) (by decide) (by norm_num)
  have s : sqrt (1/2:ℝ) ≤ 0.707106782 := (sqrt_le_iff).2 ⟨by norm_num,by norm_num⟩
  have g : G (1/2) ≤ 3.41422 := by
    simpa only [PrefixCrossedMomentsAudit.G,dyad,neg_div] using PrefixCrossedConstantsAudit.geometric_half
  have g0 : 0 ≤ G (1/2) := (G_pos (by norm_num : (0:ℝ)<1/2)).le
  have anchor : y^6*dyad (-0.0178*h) ≤ dyad (-0.0178*1230) :=
    FeeWeightedInverse.anchored (by norm_num) height 6 (by linarith only [log_two_gt_d9])
  have decay : y^6*dyad (-0.0278*h) ≤ dyad (-0.0278*1230)*dyad (-0.01*(h-1230)) := by
    rw [←dyad_add,show -0.0278*1230+ -0.01*(h-1230) = -0.0178*1230+ -0.01*h by ring,dyad_add]
    rw [show -0.0278*h = -0.0178*h+ -0.01*h by ring,dyad_add,←mul_assoc]
    exact mul_le_mul_of_nonneg_right anchor (dyad_pos _).le
  have endpt : dyad (-0.0278*1230) ≤ 5.089e-11 :=
    dyad_bound (-34.194) 5.089e-11 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let K : ℝ := (31/250)/0.56*852.572*(1.644*5.441*11.882^2)*(6.27/8)*0.707106782*1.4215*3.41422*74.529
  have d0 := (dyad_pos (-0.0278*h)).le
  calc
    _ ≤ (31/250:ℝ)/0.56*(852.572*y)*((1.644*5.441*11.882^2)*y^3)*
        (1*(6.27/8)*0.707106782*1.4215*3.41422*dyad (-0.0278*h)*(74.529*y^2)) := by
      unfold factor
      gcongr
    _ = K*(y^6*dyad (-0.0278*h)) := by unfold K; ring
    _ ≤ K*(5.089e-11*dyad (-0.01*(h-1230))) := mul_le_mul_of_nonneg_left
      (decay.trans (mul_le_mul_of_nonneg_right endpt (dyad_pos _).le)) (by unfold K; norm_num)
    _ = (K*5.089e-11)*dyad (-0.01*(h-1230)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold K; norm_num) (dyad_pos _).le

private theorem volume_nonneg {L V : ℝ} (hL : 0 < L) (volume : 0.56 ≤ V*((31/250:ℝ)*L)) : 0 ≤ V := by
  by_contra! bad
  have neg := mul_neg_of_neg_of_pos bad (mul_pos (by norm_num : (0:ℝ)<31/250) hL)
  linarith only [volume,neg]

/-- Control the signed tensor's full odd diagonal on the actual occupied
source using its common area distribution and two geometric tails. -/
private theorem actual_diagonal_decay {n t : ℕ} {terminal : ℕ → ℤ} {r V : ℝ}
    (height : 1230 ≤ height2 n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (rad : 0.4949*dyad (height2 n/2) ≤ r)
    (volume : 0.56 ≤ V*((31/250:ℝ)*logReference n))
    (T : Finset Cell) (covered : T ⊆ OccupiedSupport.boxesAt n t 0.4444 terminal)
    (li : ∀ k∈T,0<k.1) :
    let J := tailFee 1 (ScoreSieveWordMasks.comparisonCost (ShiftedTailTransport.comparisonAddressSize n))
    J*(∑ k∈T,(r/2*oddDiagonal (2^(k.1-1)) (2^k.2) r)*actualNorm n terminal k) ≤
      (0.002435*dyad (-0.01*(height2 n-1230)))*(r*V) := by
  intro J
  let h := height2 n
  let p (k : Cell) := price (2^(k.1-1)) (2^k.2) r (normalizedEnergy n terminal k)
  let total := factor h 1*(74.529*(h/1230)^2)
  have L := CompactDiagonalOccupied.height_floor height
  have hL : 1 ≤ logReference n := by linarith only [L]
  have support (k : Cell) (hk : k∈T) :=
    OccupiedBoxGeometry.box_bounds_at hL (by norm_num : (0.4444:ℝ)≤0.467) choices (covered hk)
  have totalFee := normalized_total height large rad choices T li
    (fun k hk => (support k hk).1) (fun k hk => (support k hk).2.2)
  have f : 1.644*J=PositiveNarrowPrice.fee h := by
    unfold J PositiveNarrowPrice.fee PositiveNarrowPrice.paddedJ ShiftedTailTransport.comparisonAddressSize
      HeadTailAddresses.addressSize
    rw [height2_log]
  have f0 : 0 ≤ PositiveNarrowPrice.fee h := by
    have := comparison_nonneg h
    change 0 ≤ 1.644*(PositiveNarrowPrice.paddedJ h*(2*PositiveNarrowPrice.paddedJ h+1)^2)
    positivity
  have r0 := ((mul_pos (by norm_num : (0:ℝ)<0.4949) (dyad_pos (h/2))).trans_le rad).le
  have v0 := volume_nonneg (by linarith only [hL]) volume
  have vs : (1:ℝ) ≤ V*((31/250:ℝ)/0.56*(h*log 2)) := by
    rw [show h*log 2=logReference n from height2_log n]
    linarith only [volume]
  have t0 : 0 ≤ total := mul_nonneg (factor_nonneg (by norm_num)) (by unfold h; positivity)
  calc
    _ = PositiveNarrowPrice.fee h*(∑ k∈T,p k) := by
      rw [←f,show (1.644*J)*(∑ k∈T,p k)=J*(1.644*(∑ k∈T,p k)) by ring]
      apply congrArg (fun x => J*x)
      rw [mul_sum]
      exact sum_congr rfl (fun k hk => exact_price n terminal k (li k hk))
    _ ≤ PositiveNarrowPrice.fee h*(r*total) := by
      refine mul_le_mul_of_nonneg_left (totalFee.trans_eq ?_) f0
      unfold total factor
      ring
    _ ≤ (PositiveNarrowPrice.fee h*(r*total))*(V*((31/250:ℝ)/0.56*(h*log 2))) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left vs (mul_nonneg f0 (mul_nonneg r0 t0))
    _ = ((31/250:ℝ)/0.56*(h*log 2)*PositiveNarrowPrice.fee h*total)*(r*V) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (final_scalar height) (mul_nonneg r0 v0)


theorem actual_diagonal_on_ray {n t : ℕ} {terminal : ℕ → ℤ} {r V : ℝ}
    (height : 1230 ≤ height2 n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (rad : 0.4949*dyad (height2 n/2) ≤ r)
    (volume : 0.56 ≤ V*((31/250:ℝ)*logReference n))
    (T : Finset Cell) (covered : T ⊆ OccupiedSupport.boxesAt n t 0.4444 terminal)
    (li : ∀ k∈T,0<k.1) :
    let J := tailFee 1 (ScoreSieveWordMasks.comparisonCost (ShiftedTailTransport.comparisonAddressSize n))
    J*(∑ k∈T,(r/2*oddDiagonal (2^(k.1-1)) (2^k.2) r)*actualNorm n terminal k) ≤
      0.002435*(r*V) := by
  have v0 := volume_nonneg (by linarith only [CompactDiagonalOccupied.height_floor height]) volume
  have rp := ((mul_pos (by norm_num : (0:ℝ)<0.4949) (dyad_pos (height2 n/2))).trans_le rad).le
  have small : dyad (-0.01*(height2 n-1230)) ≤ 1 :=
    (dyad_order (show -0.01*(height2 n-1230) ≤ 0 by linarith only [height])).trans_eq (by simp [dyad])
  exact (actual_diagonal_decay height large choices rad volume T covered li).trans
    (mul_le_mul_of_nonneg_right (by linarith only [small]) (mul_nonneg rp v0))

theorem actual_diagonal_on_ray_far {n t : ℕ} {terminal : ℕ → ℤ} {r V : ℝ}
    (height : 1442 ≤ height2 n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (rad : 0.4949*dyad (height2 n/2) ≤ r)
    (volume : 0.56 ≤ V*((31/250:ℝ)*logReference n))
    (T : Finset Cell) (covered : T ⊆ OccupiedSupport.boxesAt n t 0.4444 terminal)
    (li : ∀ k∈T,0<k.1) :
    let J := tailFee 1 (ScoreSieveWordMasks.comparisonCost (ShiftedTailTransport.comparisonAddressSize n))
    J*(∑ k∈T,(r/2*oddDiagonal (2^(k.1-1)) (2^k.2) r)*actualNorm n terminal k) ≤
      0.001*(r*V) := by
  have lo := (by norm_num : (1230:ℝ)≤1442).trans height
  have v0 := volume_nonneg (by linarith only [CompactDiagonalOccupied.height_floor lo]) volume
  have rp := ((mul_pos (by norm_num : (0:ℝ)<0.4949) (dyad_pos (height2 n/2))).trans_le rad).le
  have small : dyad (-0.01*(height2 n-1230)) ≤ 1/4 := by
    refine (dyad_order (show -0.01*(height2 n-1230) ≤ -2 by linarith only [height])).trans_eq ?_
    unfold dyad
    rw [show (-2:ℝ)=((-2:ℤ):ℝ) by norm_num,rpow_intCast]
    norm_num
  exact (actual_diagonal_decay lo large choices rad volume T covered li).trans
    (mul_le_mul_of_nonneg_right (by linarith only [small]) (mul_nonneg rp v0))

#print axioms actual_diagonal_on_ray
#print axioms actual_diagonal_on_ray_far

end
end OppermannP2.CompactDiagonalTail
