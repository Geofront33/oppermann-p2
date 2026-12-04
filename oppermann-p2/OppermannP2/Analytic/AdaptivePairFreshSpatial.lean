import OppermannP2.Analytic.AdaptivePairD6DecayIterated

/-! Reprice the certified pair boxes at each quarter height. -/

namespace OppermannP2.AdaptivePairFreshSpatial

open BrunBudget
open AdaptivePairCandidates (entry all_checked rectangle)
open AdaptivePairSpatialData (atBin all_spatial_words)
open HalfTable (halfTableVolume)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open private AdaptiveFirstLedger.enough_height from OppermannP2.Analytic.AdaptiveFirstLedger

def candidate (a i : ℕ) : Option ℕ :=
  let c := entry i
  AdaptivePairSpatialWord.spatialAt a c.p c.q c.level (fun k => (atBin i k).2)

def spatial (a i : ℕ) : ℕ :=
  (candidate a i).getD (scaleWord (entry i).spatial (15^(a-1956)) (16^(a-1956)))

theorem candidate_sound (theta : Theta4) (root : ThetaRoot) {n A a i w : ℕ}
    (hn : 1999 ≤ n) (height : 2^a ≤ (n^2+2*n)^4)
    (hA : A=n^2 ∨ A=n*(n+1)) (fit : i < 614) (priced : candidate a i = some w) :
    |rectangle n A (entry i)| ≤ AdaptiveWords.profileValue w*halfTableVolume n 190 := by
  let c := entry i
  obtain ⟨plo,phi,pq,_,_,_,_,_,_⟩ := all_checked fit
  have bracket := AdaptivePairError.brackets root c.penalty16 plo phi
  have words := all_spatial_words fit
  have big := AdaptivePairCandidateCounts.lastBit_ge fit
  refine AdaptivePairSpatialSound.spatial_bound_of_counts_at theta hn hA height
    plo pq (by omega) words.2.1 bracket (fun k => (atBin i k).2) ?_ priced
  intro k hk
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using AdaptivePairCandidateCounts.counts root fit hk

set_option exponentiation.threshold 10000 in
theorem spatial_sound (theta : Theta4) (root : ThetaRoot) {n A a i : ℕ}
    (ha : 1956 ≤ a) (height : 2^a ≤ (n^2+2*n)^4)
    (hA : A=n^2 ∨ A=n*(n+1)) (fit : i < 614) :
    |rectangle n A (entry i)| ≤
      AdaptiveWords.profileValue (spatial a i)*halfTableVolume n 190 := by
  cases priced : candidate a i with
  | none =>
    have score : 2^(1956+(a-1956)) ≤ (n^2+2*n)^4 := by
      rwa [Nat.add_sub_of_le ha]
    simpa only [spatial, priced, Option.getD_none] using
      AdaptivePairD6DecayIterated.spatial theta root score hA fit
  | some w =>
    have oldHeight : 2^1956 ≤ (n^2+2*n)^4 :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) ha).trans height
    rw [spatial, priced, Option.getD_some]
    exact candidate_sound theta root (AdaptiveFirstLedger.enough_height oldHeight) height hA fit priced

#print axioms spatial_sound

end OppermannP2.AdaptivePairFreshSpatial
