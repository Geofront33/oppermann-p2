import PrimeSingletonAt1000
import Batteries.Tactic.OpenPrivate

/-! The same prime-row collision and exact short-row count at a lower anchor. -/
namespace OppermannP2.PrimeSingletonAt988

open Finset Real
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open TentTailCount (reference logReference cutoff)
open TailHeight (height2 height2_log)
open D9Ray1230Assembly (admissibleTerminal sumMean)
open D9Ray1077Assembly (radiusVolume)
open D9SplitChart (mainBoxes main_boxes_covered)
open D9SplitFold (headLow)
open PrefixCrossedMomentsAudit (dyad)
open ShiftedLowSplit1230 (headShortCoordinates)
open ShiftedSingletonScalar1230 (headFee)
open ScoreSieveShiftedMass (shiftWidth)
open PrimeSingletonSplitTensor (head_price_point_of_log selectedDiagonalAt priceAt)
open PrimeSingletonScalar1077 (fee_growth_at)
open PrimeSingletonAt1000 (diagonal_sum_at)
open private other_moments correction_sum_at actual_short_cap from PrimeSingletonAt1000
open private abs_mean_le from ShiftedFoldPaid
open private dyad_pos dyad_order from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private dyad_bound from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit
open scoped Classical

local notation "b₀" => (0.442:ℝ)

noncomputable section

private def budget (h : ℝ) : ℝ :=
  89.61*(h/988)^2*dyad (-0.029*h)+10653*dyad (-0.05675*h)+
    978*dyad (-0.038*h)+400*dyad (-0.0484625*h)+256*h*dyad (-0.075*h)

private def correction (h : ℝ) : ℝ := 1200*(h/988)*dyad (-0.0575*h)

private theorem price_sum {n : ℕ} {r : ℝ} (xp : 0 < reference n) (height : 988 ≤ height2 n)
    (rad : 0.4949*dyad (height2 n/2) ≤ r) (T : Finset Cell)
    (long : ∀ x∈T,(x.1:ℝ) ≤ 0.442*height2 n) (short : ∀ x∈T,(x.2:ℝ) ≤ 0.124*height2 n)
    (area : ∀ x∈T,(x.1:ℝ)+x.2 ≤ 0.55*height2 n) :
    (∑ x∈T,priceAt 40 n r x) ≤ r*budget (height2 n) := by
  let h := height2 n
  have rp := (mul_pos (by norm_num : (0:ℝ)<0.4949) (dyad_pos (h/2))).trans_le rad
  have h₁ : 1 ≤ h/988 := (one_le_div (by norm_num : (0:ℝ)<988)).mpr height
  obtain ⟨P,I⟩ := other_moments xp ((by norm_num : (8:ℝ)≤988).trans height) rad T short area
  have D := diagonal_sum_at (by linarith only [height]) (by norm_num : (0:ℝ)≤0.442)
    (by linarith only [height]) rad T long short
  norm_num only [show (0.442/2-0.25:ℝ)= -0.029 by norm_num,
    show (0.442/2-0.27775:ℝ)= -0.05675 by norm_num] at D
  have deep : 1.073*(0.124*h-39)*dyad (-0.029*h) ≤ 89.61*(h/988)^2*dyad (-0.029*h) :=
    mul_le_mul_of_nonneg_right (by
      let y := h/988
      have eq : h=988*y := by unfold y; ring
      have y1 : 1 ≤ y := h₁
      have pay := mul_nonneg (sub_nonneg.mpr y1) (show 0 ≤ 83.512*y-39 by linarith only [y1])
      change 1.073*(0.124*h-39) ≤ 89.61*y^2
      nlinarith only [pay,eq,sq_nonneg y]) (dyad_pos _).le
  unfold priceAt
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ rp.le
  rw [sum_add_distrib,sum_add_distrib]
  unfold budget
  linarith only [D,P,I,deep]

private theorem decay {h : ℝ} (height : 988 ≤ h) (k : ℕ) {rate cap : ℝ}
    (slope : (k:ℝ)/988+log 2*rate ≤ 0) (first : dyad (rate*988) ≤ cap) :
    (h/988)^k*dyad (rate*h) ≤ cap :=
  (FeeWeightedInverse.anchored (by norm_num : (0:ℝ)<988) height k slope).trans first

set_option maxHeartbeats 550000 in
private theorem normalized {n : ℕ} (height : 988 ≤ height2 n) :
    (31/250:ℝ)/0.56*logReference n*(headFee n*budget (height2 n)+correction (height2 n)) ≤ 0.00036 := by
  let h := height2 n
  let y := h/988
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ)≤988).trans height
  have y0 : 0 ≤ y := by unfold y; positivity
  have hp : h=988*y := by unfold y; ring
  have L0 : 0 ≤ logReference n := by rw [←height2_log]; exact mul_nonneg h0 (log_nonneg (by norm_num))
  have Lcap : logReference n ≤ 684.83*y := by
    rw [←height2_log]
    have m := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le h0
    unfold y h at *
    linarith only [m,h0]
  obtain ⟨fee0,fee⟩ := fee_growth_at (by norm_num) (by norm_num) height
  have B0 : 0 ≤ budget h := by
    unfold budget
    positivity [dyad_pos (-0.029*h),dyad_pos (-0.05675*h),dyad_pos (-0.038*h),
      dyad_pos (-0.0484625*h),dyad_pos (-0.075*h)]
  have C0 : 0 ≤ correction h := by unfold correction; positivity [dyad_pos (-0.0575*h)]
  have D : y^4*dyad (-0.029*h) ≤ 2.371e-9 := decay height 4 (by linarith only [Real.log_two_gt_d9])
    (dyad_bound (-28.652) 2.371e-9 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have S : y^2*dyad (-0.05675*h) ≤ 1.323e-17 := decay height 2 (by linarith only [Real.log_two_gt_d9])
    (dyad_bound (-56.069) 1.323e-17 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have P : y^2*dyad (-0.038*h) ≤ 4.991e-12 := decay height 2 (by linarith only [Real.log_two_gt_d9])
    (dyad_bound (-37.544) 4.991e-12 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have I : y^2*dyad (-0.0484625*h) ≤ 4.1e-15 := decay height 2 (by linarith only [Real.log_two_gt_d9])
    ((dyad_order (show (-0.0484625:ℝ)*988 ≤ -47.8 by norm_num)).trans
      (dyad_bound (-47.8) 4.1e-15 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  have J : y^3*dyad (-0.075*h) ≤ 4.94e-23 := decay height 3 (by linarith only [Real.log_two_gt_d9])
    (dyad_bound (-74.1) 4.94e-23 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have C : y^2*dyad (-0.0575*h) ≤ 7.916e-18 := decay height 2 (by linarith only [Real.log_two_gt_d9])
    (dyad_bound (-56.81) 7.916e-18 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  let A : ℝ := (31/250)/0.56*684.83
  calc
    _ ≤ (31/250:ℝ)/0.56*(684.83*y)*((10.647*y)*budget h+correction h) := by gcongr
    _ = A*(10.647*(89.61*(y^4*dyad (-0.029*h))+10653*(y^2*dyad (-0.05675*h))+
        978*(y^2*dyad (-0.038*h))+400*(y^2*dyad (-0.0484625*h))+256*988*(y^3*dyad (-0.075*h)))+
        1200*(y^2*dyad (-0.0575*h))) := by
      unfold A budget correction
      change (31/250:ℝ)/0.56*(684.83*y)*((10.647*y)*(89.61*y^2*dyad (-0.029*h)+10653*dyad (-0.05675*h)+
        978*dyad (-0.038*h)+400*dyad (-0.0484625*h)+256*h*dyad (-0.075*h))+
        1200*y*dyad (-0.0575*h)) = _
      have hc : 256*h=256*988*y := by linarith only [hp]
      rw [hc]
      ring
    _ ≤ A*(10.647*(89.61*2.371e-9+10653*1.323e-17+978*4.991e-12+400*4.1e-15+256*988*4.94e-23)+
        1200*(7.916e-18)) := by gcongr
    _ ≤ _ := by norm_num [A]

theorem singleton_on_ray {n A B : ℕ} {terminal : ℕ → ℤ}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (wide : 2 ≤ B-A) (height : 988 ≤ height2 n) (large : 3 ≤ cutoff n)
    (rad : 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ))
    (volume : 0.56/((31/250:ℝ)*logReference n) ≤ Volume.sieveVolume (cutoff n))
    (choices : admissibleTerminal n terminal) :
    |sumMean n (mainBoxes n b₀ terminal) (fun k s => headLow n A B s b₀ terminal k)| ≤ 0.00036*radiusVolume n A B := by
  let K := mainBoxes n b₀ terminal
  let T := K.filter fun k => (headShortCoordinates n b₀ terminal k).Nonempty
  let h := height2 n
  let L := logReference n
  let r : ℝ := halfRadius (B-A)
  have r0 : 0 ≤ r := by unfold r; positivity
  have W0 : 0 < shiftWidth L := by simp [shiftWidth]
  have logL : 1 ≤ L := by
    have low := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ)≤2))
    rw [height2_log] at low
    linarith only [low,Real.log_two_gt_d9]
  have L0 : 0 < L := by linarith only [logL]
  have sub : T ⊆ K := filter_subset _ _
  have covered : T ⊆ OccupiedSupport.boxesAt n 0 b₀ terminal := sub.trans main_boxes_covered
  have box (k : Cell) (hk : k∈T) := OccupiedBoxGeometry.box_bounds_at logL
    (by norm_num : b₀ ≤ 0.467) choices (covered hk)
  have high (k : Cell) (hk : k∈T) : (k.1:ℝ) ≤ 0.442*h := (box k hk).1
  have short (k : Cell) (hk : k∈T) : (k.2:ℝ) ≤ 0.124*h := actual_short_cap large (mem_filter.mp hk).2
  have area (k : Cell) (hk : k∈T) : (k.1:ℝ)+k.2 ≤ 0.55*h := (box k hk).2.2
  have long (k : Cell) (hk : k∈T) : 0 < k.1 := by
    have side := (mem_filter.mp (mem_filter.mp (sub hk)).1).2.1
    exact_mod_cast (show (0:ℝ)<k.1 by linarith only [side,height])
  have fees := fee_growth_at (by norm_num) (by norm_num) height
  have p := price_sum (by positivity : 0 < reference n) height rad T high short area
  have c := correction_sum_at (by norm_num) (by norm_num) height rad T
    (fun k hk => (high k hk).trans (by linarith only [height])) short
  have L124 : 124 ≤ L := by
    unfold L
    have lower := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ)≤2))
    rw [height2_log] at lower
    linarith only [lower,Real.log_two_gt_d9]
  have normPrice := normalized height
  have norm : headFee n*budget h+correction h ≤ 0.00036*(0.56/((31/250:ℝ)*L)) := by
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (by positivity : 0 < (31/250:ℝ)*L)).mpr
    calc
      _ = ((31/250:ℝ)/0.56*L*(headFee n*budget h+correction h))*0.56 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right normPrice (by norm_num)
  apply abs_mean_le W0
  intro s _ t _
  have mask : (∑ k∈T,headLow n A B (s+t) b₀ terminal k) = ∑ k∈K,headLow n A B (s+t) b₀ terminal k := by
    apply sum_subset sub
    intro k hk absent
    have empty : headShortCoordinates n b₀ terminal k = ∅ :=
      not_nonempty_iff_eq_empty.mp (fun present => absent (mem_filter.mpr ⟨hk,present⟩))
    simp [headLow,empty]
  rw [←mask]
  calc
    _ ≤ ∑ k∈T,|headLow n A B (s+t) b₀ terminal k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k∈T,(headFee n*priceAt 40 n r k+2*dyad k.1) := sum_le_sum fun k hk =>
      head_price_point_of_log (by norm_num : (39:ℝ) < 40) theta hn ha hab hb L124 wide large (by norm_num : b₀ ≤ 0.467) choices (covered hk) (long k hk)
    _ = headFee n*(∑ k∈T,priceAt 40 n r k)+(∑ k∈T,2*dyad k.1) := by rw [sum_add_distrib,←mul_sum]
    _ ≤ headFee n*(r*budget h)+r*correction h := add_le_add (mul_le_mul_of_nonneg_left p fees.1) c
    _ = r*(headFee n*budget h+correction h) := by ring
    _ ≤ r*(0.00036*(0.56/((31/250:ℝ)*L))) := mul_le_mul_of_nonneg_left norm r0
    _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left volume (by norm_num)) r0).trans_eq
      (by unfold r radiusVolume; ring)


#print axioms singleton_on_ray

end
end OppermannP2.PrimeSingletonAt988
