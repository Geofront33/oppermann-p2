import OppermannP2.Analytic.AdaptiveFirstD9Reduction
import OppermannP2.Analytic.AdaptivePairCandidateCounts
import OppermannP2.Analytic.AdaptivePairSpatialSound
import OppermannP2.WeightedFirstD9Interval

/-! The complete sieve, marked debit and pair refund for quarter height
1956, with the two Chebyshev inputs exposed. -/

namespace OppermannP2.AdaptiveFirstD9Verified

open Finset LegendreP2
open AdaptivePairCandidates (entry all_checked rectangle)
open AdaptivePairSpatialData (atBin all_spatial_words)
open AdaptiveFirstLedger (halves)
open DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open HalfTable (halfTableVolume)
open WeightedFirstD9Interval (lower upper height_iff)
open private enough_height from OppermannP2.Analytic.AdaptiveFirstLedger

set_option exponentiation.threshold 10000 in
theorem spatial (theta : Theta4) (root : ThetaRoot) {n A i : ℕ}
    (height : 2^1956 ≤ (n^2+2*n)^4) (hA : A=n^2 ∨ A=n*(n+1)) (fit : i < 614) :
    |rectangle n A (entry i)| ≤ AdaptiveWords.profileValue (entry i).spatial * halfTableVolume n 190 := by
  let c := entry i
  obtain ⟨plo,phi,pq,_,_,_,_,_,_⟩ := all_checked fit
  have bracket := AdaptivePairError.brackets root c.penalty16 plo phi
  have words := all_spatial_words fit
  have big := AdaptivePairCandidateCounts.lastBit_ge fit
  refine AdaptivePairSpatialSound.spatial_bound_of_counts theta (enough_height height) hA height
    plo pq (by omega) words.2.1 bracket (fun k => (atBin i k).2) ?_ words.1
  intro k hk
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using AdaptivePairCandidateCounts.counts root fit hk

set_option exponentiation.threshold 10000 in
/-- Both half intervals in the first fully replayed D9 band. -/
theorem holdsAt (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lo : lower ≤ n) (hi : n ≤ upper) : HoldsAt n := by
  obtain ⟨bot,top⟩ := (height_iff n).2 ⟨lo,hi⟩
  apply AdaptiveFirstD9Reduction.holdsAt_of_spatial theta root bot top
  intro A hA i
  exact spatial theta root bot (by simpa only [halves,mem_insert,mem_singleton] using hA) i.isLt

#print axioms holdsAt

end OppermannP2.AdaptiveFirstD9Verified
