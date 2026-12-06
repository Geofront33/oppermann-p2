import OppermannP2.Analytic.HeadTail.HeadTailSingletonFoldBudgetAudit
import OppermannP2.Analytic.HeadTail.HeadTailExceptionalPriceAudit

/-! The physical singleton contribution spends exactly the scalar
allowance reserved for the singleton boxes on the entire log ray. -/

namespace OppermannP2.HeadTailSingletonBudget

open Finset
open TentTailCount (cutoff reference logReference)
open HeadTailLowFootprint (height2 boxes)
open HeadTailExceptional (headContribution headShortCoordinates head_on_projections head_average_price)
open HeadTailIdentityPrice (boxPrice)
open ScoreSieveShiftedMass (shiftWidth triangularMean)
open ScoreSieveWordMasks (comparisonCost)
open HeadTailAddresses (addressSize)
open LegendreP2.FullScore (Cell)
open EulerScoreLaw (law)
open ScoreSievePhysicalAxes (ordinarySet)
open PrefixCrossedMomentsAudit (dyad)
open LegendreP2.DyadicPrimeMass (Theta4)
open private lambda from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit
open scoped Classical

noncomputable section

set_option maxHeartbeats 500000 in
/-- The singleton contribution, including all nonidentity folds, is
bounded on the original fourier boxes. Empty singleton rows vanish. -/
theorem singleton_on_ray_of_occupied_long_index {n A B : ℕ} {terminal : ℕ → ℤ} (T : Finset Cell)
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (wide : 2 ≤ B-A) (height : 1000 ≤ logReference n) (large : 3 ≤ cutoff n) (xp : 0 < reference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (covered : T ⊆ boxes n 0 terminal) (longIndex : ∀ k ∈ T, (headShortCoordinates n terminal k).Nonempty → 0<k.1)
    (radius : lambda*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ)) :
    let W := shiftWidth (logReference n)
    let J := comparisonCost (addressSize n)
    (∑ k∈T,|triangularMean W (fun s => headContribution n A B s terminal k)|) ≤
      ((halfRadius (B-A):ℝ)/logReference n)*HeadTailBudgetParts.singleton (height2 n) J := by
  intro W J
  let active := T.filter (fun k => (headShortCoordinates n terminal k).Nonempty)
  let rL : ℝ := (halfRadius (B-A):ℝ)/logReference n
  have hJ : 0 ≤ J := (HeadTailAddresses.padding height).nonneg
  have restrict : (∑ k∈T,|triangularMean W (fun s => headContribution n A B s terminal k)|) =
      ∑ k∈active,|triangularMean W (fun s => headContribution n A B s terminal k)| := by
    symm
    apply sum_subset (filter_subset ..)
    intro k hk off
    have empty : headShortCoordinates n terminal k = ∅ :=
      not_nonempty_iff_eq_empty.mp (fun ht => off (mem_filter.mpr ⟨hk,ht⟩))
    have zero (s : ℕ) : headContribution n A B s terminal k=0 := by
      rw [head_on_projections,empty,sum_empty]
    rw [funext zero]
    simp [triangularMean]
  have occ (k : Cell) (hk : k∈active) :
      k∈boxes n 0 terminal ∧ (headShortCoordinates n terminal k).Nonempty :=
    ⟨covered (mem_filter.mp hk).1,(mem_filter.mp hk).2⟩
  have coverActive : active ⊆ boxes n 0 terminal := fun k hk => (occ k hk).1
  have head := head_average_price active theta hn ha hab hb wide height large xp choices coverActive
    (fun k hk => longIndex k (mem_filter.mp hk).1 (occ k hk).2)
  have I := sum_identity_prices active large xp height choices occ radius
  have F := head_active_fold_budget (A:=A) (B:=B) active large xp height choices coverActive radius
  rw [restrict,singleton_eq]
  apply head.trans
  have fee : 0.896*(2*J+1) ≤ 1.162075*(2*J+1) :=
    mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have price0 : 0 ≤ ∑ k∈active,boxPrice n A B k 1 :=
    sum_nonneg fun k _ => HeadTailBoxKernel.quotientPrice_nonneg n A B 1 (2^k.1) (2^k.2) _ _ zero_le_one
  have capI := (mul_le_mul_of_nonneg_right fee price0).trans
    (mul_le_mul_of_nonneg_left I (show 0 ≤ 1.162075*(2*J+1) by positivity))
  exact (add_le_add capI F).trans_eq (by change _ = rL*_; ring)

/-- Apply the singleton budget directly on boxes with positive long index. -/
theorem singleton_on_ray_of_long_index {n A B : ℕ} {terminal : ℕ → ℤ} (T : Finset Cell)
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (wide : 2 ≤ B-A) (height : 1000 ≤ logReference n) (large : 3 ≤ cutoff n) (xp : 0 < reference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (covered : T ⊆ boxes n 0 terminal) (longIndex : ∀ k ∈ T, 0<k.1)
    (radius : lambda*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ)) :
    let W := shiftWidth (logReference n)
    let J := comparisonCost (addressSize n)
    (∑ k∈T,|triangularMean W (fun s => headContribution n A B s terminal k)|) ≤
      ((halfRadius (B-A):ℝ)/logReference n)*HeadTailBudgetParts.singleton (height2 n) J :=
  singleton_on_ray_of_occupied_long_index T theta hn ha hab hb wide height large xp choices covered (fun k hk _ => longIndex k hk) radius

#print axioms singleton_on_ray_of_long_index


end
end OppermannP2.HeadTailSingletonBudget
