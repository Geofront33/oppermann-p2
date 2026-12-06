import OppermannP2.Analytic.D8MixedRefund
import OppermannP2.D9Ledger

/-! Assemble disjoint signed boxes and same-bit events in the actual D8
refund. This does not read any physical-pair ledger or route list. -/

namespace OppermannP2.D8RefundAssembly

open Finset LegendreP2 SievePointwise
open scoped Classical

open LegendreP2.DyadicPrimeMass (boundary)
open HalfTable (halfTableVolume)
open FineD9 (ledgerPairs primePairBit)
open private event charge from OppermannP2.Analytic.D8MixedRefund

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 400000

/-- The selected ledger boxes and equal-bit events consume one D8 refund. -/
theorem ledger_sum {n A Z J Y : ℕ} (hA : 1 ≤ A)
    (boxes : Finset (ℕ×ℕ)) (off : ∀ b ∈ boxes, b.1 < b.2)
    (I : Finset ℕ) (cut : ∀ p ∈ I, boundary Z ≤ ((2:ℕ)^p:ℕ)) :
    (∑ b ∈ boxes, ∑ r ∈ ledgerPairs Z J Y with primePairBit r = b,
      SieveMass.pairRefundMass n A J Y r) +
      (∑ p ∈ I, ∑ m ∈ SieveMass.halfInterval n A,
        if event p m then halfTent n A m*charge J Y p else 0) ≤
      ∑ m ∈ halfSupport n A (boundary Z), halfTent n A m*refund J Y m := by
  let slice := fun b => (ledgerPairs Z J Y).filter (fun r => primePairBit r = b)
  let pairs := boxes.biUnion slice
  have disjoint : (boxes : Set (ℕ×ℕ)).PairwiseDisjoint slice := by
    intro b _ c _ distinct
    apply disjoint_left.mpr
    intro r h₁ h₂
    exact distinct ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
  have allowed r (hr : r ∈ pairs) : r.1.Prime ∧ r.2.Prime ∧ r.1<r.2 ∧
      boundary Z ≤ (r.1:ℝ) ∧ Nat.log 2 r.1 ≠ Nat.log 2 r.2 := by
    obtain ⟨b, hb, inside⟩ := mem_biUnion.mp hr
    obtain ⟨inLedger, tags⟩ := mem_filter.mp inside
    unfold ledgerPairs at inLedger
    obtain ⟨members, order, cutoff⟩ := mem_filter.mp inLedger
    obtain ⟨left, right⟩ := mem_product.mp members
    have distinct := off b hb
    rw [← tags, primePairBit] at distinct
    exact ⟨(Nat.mem_primesBelow.mp left).2, (Nat.mem_primesBelow.mp right).2,
      order, cutoff, distinct.ne⟩
  change (∑ b ∈ boxes, ∑ r ∈ slice b, SieveMass.pairRefundMass n A J Y r) + _ ≤ _
  rw [← sum_biUnion disjoint]
  exact D8SameBitTriples.mixed_refund hA _ _ _ I cut pairs allowed

/-- Add an analytic credit for each distinct-bit box once, together
with the same-bit credits. The real credits are allowed to be negative. -/
theorem mixed_sum {n A Z J Y : ℕ} (hA : 1 ≤ A)
    (boxes : Finset (ℕ×ℕ)) (off : ∀ b ∈ boxes, b.1 < b.2)
    (I : Finset ℕ) (cut : ∀ p ∈ I, boundary Z ≤ ((2:ℕ)^p:ℕ))
    (offCredit : (ℕ×ℕ) → ℝ) (sameCredit : ℕ → ℝ)
    (offSound : ∀ b ∈ boxes, offCredit b * halfTableVolume n Z ≤
      ∑ r ∈ ledgerPairs Z J Y with primePairBit r = b, SieveMass.pairRefundMass n A J Y r)
    (sameSound : ∀ p ∈ I, sameCredit p * halfTableVolume n Z ≤
      ∑ m ∈ SieveMass.halfInterval n A, if event p m then halfTent n A m*charge J Y p else 0) :
    ((∑ b ∈ boxes, offCredit b)+(∑ p ∈ I, sameCredit p))*halfTableVolume n Z ≤
      ∑ m ∈ halfSupport n A (boundary Z), halfTent n A m*refund J Y m := by
  rw [add_mul, sum_mul, sum_mul]
  exact (add_le_add (sum_le_sum offSound) (sum_le_sum sameSound)).trans (ledger_sum hA boxes off I cut)

#print axioms ledger_sum
#print axioms mixed_sum

end
end OppermannP2.D8RefundAssembly
