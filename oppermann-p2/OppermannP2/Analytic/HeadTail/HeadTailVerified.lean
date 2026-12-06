import OppermannP2.Analytic.HeadTail.HeadTailFourierSumAudit
import OppermannP2.Analytic.HeadTail.HeadTailTailFoldPaidAudit
import OppermannP2.Analytic.HeadTail.HeadTailSingletonActualAudit

/-! Uniform fixed-window counting from the explicit main-term threshold. -/
namespace OppermannP2.HeadTailVerified

open Finset Real ScoreSieveShiftedMass
open TentTailCount (reference logReference cutoff)
open HeadTailLowFootprint (height2 boxes_at_zero)
open HeadTailExceptional (fourierBoxes)
open private signedMass_le_counts from OppermannP2.Analytic.TentTailCount
open scoped Classical

noncomputable section

def IsRoughP2 (n m : ℕ) : Prop :=
  IsP2 m ∧ ∀ p : ℕ, p.Prime → p ∣ m → cutoff n ≤ p

theorem fourier_price {n A B : ℕ} (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (height : 1000 ≤ logReference n) (length : 0.99 * sqrt (reference n) ≤ ((B-A:ℕ):ℝ)) :
    HeadTailFourierBridge.FourierPriceBound n A B := by
  obtain ⟨xp,wide,large,radius⟩ := HeadTailFourierBridge.ray_parameters hn ha hab hb height length
  intro terminal choices
  have covered : fourierBoxes n terminal ⊆ HeadTailLowFootprint.boxes n 0 terminal := by
    rw [boxes_at_zero]
    exact filter_subset _ _
  have lp : 0 ≤ logReference n := by linarith only [height]
  have h0 : 0 ≤ height2 n := div_nonneg lp (log_nonneg (by norm_num))
  have longIndex : ∀ k∈fourierBoxes n terminal, 0 < k.1 := by
    intro k hk
    exact Nat.cast_pos.mp ((mul_nonneg (by norm_num : (0:ℝ) ≤ 0.1) h0).trans_lt (mem_filter.mp hk).2.1)
  exact HeadTailFourierSum.sum_on_ray theta hn ha hab hb wide height large xp choices radius
    (HeadTailSingletonBudget.singleton_on_ray_of_long_index _ theta hn ha hab hb wide height large
      xp choices covered longIndex radius)
    (HeadTailTailFoldPaid.folded_on_ray theta hn ha hab hb wide height large xp choices radius _ covered)

/-- The triangular support already enforces the prime cutoff. Carry that
condition through the mass-to-count step and the square-factor allowance. -/
theorem rough_count_at_of_theta {n A B : ℕ} (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A < B) (hb : B ≤ n^2+2*n)
    (height : 1000 ≤ logReference n) (length : 0.99 * sqrt (reference n) ≤ ((B-A:ℕ):ℝ)) :
    ((B-A:ℕ):ℝ)/(425*logReference n) < (((Ioo A B).filter (IsRoughP2 n)).card:ℝ) := by
  let H : ℝ := (B-A:ℕ)
  let L := logReference n
  let r : ℝ := halfRadius (B-A)
  let V := Volume.sieveVolume (cutoff n)
  let W := (Ioo A B).filter fun m => ∀ p : ℕ, p.Prime → p ∣ m → cutoff n ≤ p
  have lp : 0 < L := by dsimp [L]; linarith only [height]
  have h0 : 0 ≤ H := Nat.cast_nonneg _
  have r0 : 0 ≤ r := Nat.cast_nonneg _
  have box := HeadTailFourierBridge.box_price_of_fourier hn ha hab.le hb height length
    (fourier_price theta hn ha hab.le hb height length)
  have low := HeadTailScalarBridge.low_of_price theta height box
  have spatial := HeadTailRemainderBridge.spatial_of_low_bound theta hn ha hab.le hb height length low
  obtain ⟨_,_,large,_⟩ := HeadTailFourierBridge.ray_parameters hn ha hab.le hb height length
  have mass := mass_of_averaged_bounds lp large
    (ScoreSieveShiftSensitivity.shifted_main theta height).le (abs_le.mp spatial).1
  have cover : SievePointwise.halfSupport (B-A) A (cutoff n) ⊆ W := by
    intro m hm
    obtain ⟨⟨lo,hi⟩,rough⟩ := SievePointwise.mem_halfSupport.mp hm
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨lo,hi.trans_le (by unfold halfRadius; omega)⟩,rough⟩
  have upper := signedMass_le_counts hn ha hab.le hb cover
  obtain ⟨rounded, radius⟩ := ScoreSieveCount.radius_of_window_at_1000 height length
  have power0 : 0 ≤ reference n^(14/29:ℝ) := rpow_nonneg (Nat.cast_nonneg _) _
  have radius' : reference n^(14/29:ℝ) ≤ r := by dsimp [r]; linarith only [radius,power0]
  have squareLoss := mul_lt_mul_of_pos_left
    (TentTailCount.square_count_small_at_1000 ha hab.le hb theta height radius')
    (by norm_num : (0:ℝ) < 112/125)
  have massCount :
      (0.00681-0.005855-(112/125:ℝ)*0.000001)*(r*V) <
        (112/125:ℝ)*((W.filter IsP2).card:ℝ) := by
    change (0.00681-0.005855)*(r*V) ≤ _ at mass
    change _ ≤ (112/125:ℝ)*(((W.filter IsP2).card:ℝ)+_) at upper
    change _ < (112/125:ℝ)*(0.000001*(r*V)) at squareLoss
    linarith only [mass,upper,squareLoss]
  have volume : (0.56:ℝ)/((31/250:ℝ)*L) ≤ V := by
    apply (div_le_iff₀ (by positivity : 0 < (31/250:ℝ)*L)).mpr
    simpa only [show (0.56:ℝ) = 14/25 by norm_num] using
      (TentTailCount.volume_lower_at_1000 theta height).le
  have scale : (0.49*0.56/(31/250):ℝ)*(H/L) ≤ r*V :=
    (le_of_eq (by ring)).trans (mul_le_mul rounded volume (by positivity) r0)
  have ratio : (112/125:ℝ)*(H/(425*L)) ≤
      (0.00681-0.005855-(112/125:ℝ)*0.000001)*(r*V) := by
    calc
      _ = ((112/125:ℝ)/425)*(H/L) := by ring
      _ ≤ ((0.00681-0.005855-(112/125:ℝ)*0.000001)*(0.49*0.56/(31/250)))*(H/L) :=
        mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg h0 lp.le)
      _ = (0.00681-0.005855-(112/125:ℝ)*0.000001)*((0.49*0.56/(31/250))*(H/L)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left scale (by norm_num)
  have count : H/(425*L) < ((W.filter IsP2).card:ℝ) :=
    lt_of_mul_lt_mul_left (ratio.trans_lt massCount) (by norm_num)
  have counted : W.filter IsP2 = (Ioo A B).filter (IsRoughP2 n) := by
    ext m
    simp only [W,mem_filter,IsRoughP2]
    tauto
  simpa only [counted] using count

theorem rough_count_at {n A B : ℕ}
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A < B) (hb : B ≤ n^2+2*n)
    (height : 1000 ≤ logReference n) (length : 0.99 * sqrt (reference n) ≤ ((B-A:ℕ):ℝ)) :
    ((B-A:ℕ):ℝ)/(425*logReference n) < (((Ioo A B).filter (IsRoughP2 n)).card:ℝ) :=
  rough_count_at_of_theta CompactThetaCount.theta4 hn ha hab hb height length

theorem count_at {n A B : ℕ}
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A < B) (hb : B ≤ n^2+2*n)
    (height : 1000 ≤ logReference n) (length : 0.99 * sqrt (reference n) ≤ ((B-A:ℕ):ℝ)) :
    ((B-A:ℕ):ℝ)/(425*logReference n) < (((Ioo A B).filter IsP2).card:ℝ) := by
  apply (rough_count_at hn ha hab hb height length).trans_le
  exact Nat.cast_le.mpr (card_le_card fun m hm => mem_filter.mpr
    ⟨(mem_filter.mp hm).1,(mem_filter.mp hm).2.1⟩)

theorem holdsAt {n : ℕ}
    (start : 2^1956 ≤ (n^2+2*n)^4) : HoldsAt n :=
  HeadTailFiniteBridge.holdsAt_of_high_counts (by norm_num : (0:ℝ) ≤ 425) count_at start

#print axioms fourier_price
#print axioms rough_count_at_of_theta
#print axioms rough_count_at
#print axioms count_at
#print axioms holdsAt

end
end OppermannP2.HeadTailVerified
