import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.SDiff

/-! Account for the same finite refund box through at most one of the two bounds. -/

namespace OppermannP2.AdaptiveD9BandPairPartition

open Finset

theorem sum_paid_and_unpaid {α : Type*} [DecidableEq α]
    (boxes paid choices : Finset α) (insidePaid : paid ⊆ boxes) (insideChoices : choices ⊆ boxes)
    (physical analytic : α→ℕ) :
    (∑ b∈paid, physical b)+(∑ b∈choices \ paid, analytic b) ≤
      ∑ b∈boxes, max (physical b) (analytic b) := by
  have inside : paid ∪ (choices \ paid) ⊆ boxes :=
    union_subset insidePaid (sdiff_subset.trans insideChoices)
  have disjoint : Disjoint paid (choices \ paid) := by
    apply disjoint_left.mpr
    intro b paidBox chosenBox
    exact (mem_sdiff.mp chosenBox).2 paidBox
  have total := sum_le_sum_of_subset_of_nonneg inside
    (f:=fun b => max (physical b) (analytic b)) (fun _ _ _ => Nat.zero_le _)
  rw [sum_union disjoint] at total
  exact (add_le_add (sum_le_sum (fun b _ => le_max_left (physical b) (analytic b)))
    (sum_le_sum (fun b _ => le_max_right (physical b) (analytic b)))).trans total

theorem sum_routes_unpaid_le {ι α : Type*} [Fintype ι] [DecidableEq α]
    (route : ι→α) (injective : Function.Injective route) (boxes paid : Finset α)
    (inside : ∀ i, route i∈boxes) (price : α→ℕ) :
    (∑ i : ι, if route i∈paid then 0 else price (route i)) ≤
      ∑ b∈boxes \ paid, price b := by
  let unpaidPrice := fun b => if b∈paid then 0 else price b
  change (∑ i : ι, unpaidPrice (route i)) ≤ _
  rw [←sum_image (fun i _ j _ equal => injective equal)]
  have subset : ((univ.image route).filter fun b => b∉paid) ⊆ boxes \ paid := by
    intro b hb
    obtain ⟨member,outside⟩ := mem_filter.mp hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp member
    exact mem_sdiff.mpr ⟨inside i,outside⟩
  have exactSum : (∑ b∈(univ.image route).filter (fun b => b∉paid), price b) =
      ∑ b∈univ.image route, unpaidPrice b := by
    rw [sum_filter]
    apply sum_congr rfl
    intro b _
    by_cases h : b∈paid <;> simp [unpaidPrice,h]
  rw [←exactSum]
  exact sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => Nat.zero_le _)

#print axioms sum_paid_and_unpaid
#print axioms sum_routes_unpaid_le

end OppermannP2.AdaptiveD9BandPairPartition
