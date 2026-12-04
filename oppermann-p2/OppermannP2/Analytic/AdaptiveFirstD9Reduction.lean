import OppermannP2.Analytic.AdaptivePairLedger
import OppermannP2.Analytic.WeightedFirstMarkedSlack3Exact

/-! The height-1956 D9 margin with the tightened marked ledger and cropped
pair refunds. -/

namespace OppermannP2.AdaptiveFirstD9Reduction

open Finset LegendreP2
open AdaptiveFirstLedger (halves)
open AdaptivePairCandidates (entry rectangle)
open DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open HalfTable (halfTableVolume)
open private enough48 from OppermannP2.Analytic.WeightedFirstMarkedChecks

theorem margin :
    (AdaptiveFirstLedger.grossWord:ℤ) - 8683453614935 -
      (AdaptiveFirstLedger.squareWord:ℤ) + 327674666539 = 16930736 := by
  rw [AdaptiveFirstLedger.ledger_words.2.1, AdaptiveFirstLedger.ledger_words.2.2]
  decide +kernel

/-- The Chebyshev estimates and the selected pair-spatial bounds imply
both half-interval statements at this height. -/
theorem holdsAt_of_spatial (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lo : 2^1956 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^1957)
    (spatial : ∀ A ∈ halves n, ∀ i : Fin 614,
      |rectangle n A (entry i)| ≤ AdaptiveWords.profileValue (entry i).spatial*halfTableVolume n 190) :
    HoldsAt n := by
  apply WeightedFirstMarkedSlack3Exact.holdsAt_of_refund theta root lo hi _ (by decide : 327657735804 ≤ 327674666539)
  intro A hA
  have hn : 2^48 ≤ n := enough48 lo
  have key : (n+1)^2-1 = n^2+2*n := by
    rw [show (n+1)^2 = n^2+2*n+1 by ring, Nat.add_sub_cancel]
  have Apos : 1 ≤ A := by
    have h' : A = n^2 ∨ A = n*(n+1) := by
      simpa only [halves, mem_insert, mem_singleton] using hA
    have nt : 0 < n := (by decide : 0 < (2:ℕ)^48).trans_le hn
    rcases h' with rfl | rfl
    · exact Nat.succ_le_of_lt (by positivity)
    · exact Nat.succ_le_of_lt (by positivity)
  have height : (2:ℕ)^1956 ≤ ((n+1)^2-1)^4 :=
    Eq.mpr (congrArg (fun x : ℕ => (2:ℕ)^1956 ≤ x^4) key) lo
  exact AdaptivePairLedger.refund_of_spatial theta root hn Apos height (spatial A hA)

#print axioms margin
#print axioms holdsAt_of_spatial

end OppermannP2.AdaptiveFirstD9Reduction
