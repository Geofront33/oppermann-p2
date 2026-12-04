import OppermannP2.Analytic.AdaptiveD9Physical1972

/-! The nineteen physical boxes at any later quarter score, with the
verified sixteenth-bit reciprocal bounds and the same packed sieve. -/

namespace OppermannP2.AdaptiveD9PhysicalRepriced

open Finset LegendreP2 FineD9
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open HalfTable (Bounds scale halfTableVolume quarterPrefix)
open HalfTable.Packed.FirstD9Pairs (lifted lifted_sound)
open AdaptiveD9Physical1972 (boxes)
open private bounds from OppermannP2.Analytic.AdaptiveD9Physical1972
open AdaptiveD9SharpMass (StrongTheta)
open AdaptiveD9SharpFinePair (creditWord credit_word_sound)
open private P P_eq fiber region sum_fibers from OppermannP2.Analytic.AdaptiveD9RefundByBox
open private bin_log from OppermannP2.D9PairBoxes
open private rangePairs_subset_ledger from OppermannP2.D9Ledger

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

noncomputable section

attribute [local irreducible] P Nat.primesBelow

private def tiles (k J Y : ℕ) (b : ℕ×ℕ) := localFineTiles (2*k+3945) 0 190 J Y 252 b

def boxWord (k J Y p q : ℕ) : ℕ :=
  ∑ i ∈ tiles k J Y (p,q), creditWord (lifted k (pairCutoff i.1)) 0 190 J Y i.1 i.2

def word (k J Y : ℕ) : ℕ := ∑ b ∈ boxes, boxWord k J Y b.1 b.2

private theorem box_sound (theta : Theta4) (root : ThetaRoot) (strong : StrongTheta) {n A k J Y : ℕ}
    (width : 2*k ≤ 3945) (ypos : 0 < Y) (jy : Y ≤ J)
    (hn : 2^48 ≤ n) (height : 2^(1956+k) ≤ ((n+1)^2-1)^4) (b : ℕ×ℕ) (hb : b∈boxes) :
    (boxWord k J Y b.1 b.2:ℝ)*Y*halfTableVolume n 190 ≤ (scale:ℝ)*∑ r ∈ fiber b,
      SieveMass.pairRefundMass n A J Y r := by
  have bcap := bounds hb
  have np : 2 ≤ n := (by decide : 2 ≤ (2:ℕ)^48).trans hn
  have indices (i : ℕ×ℕ) (hi : i∈tiles k J Y b) :
      760 ≤ i.1 ∧ i.1 < 1008 ∧ i.2 < 16*(b.2+1) ∧ i.1 ≤ i.2 ∧ pairAddress 0 i.1 i.2 < 2*k+3945 := by
    have h := mem_filter.mp hi
    have ⟨p,q⟩ := mem_product.mp h.1
    have pi := mem_Ico.mp p
    have qi := mem_Ico.mp q
    exact ⟨by omega,by omega,by omega,h.2.1,h.2.2.1⟩
  have sub : (tiles k J Y b).biUnion (fun i => pairs i.1 i.2) ⊆ fiber b := by
    intro r hr
    obtain ⟨i,hi,hr⟩ := mem_biUnion.mp hr
    have ij := indices i hi
    have maxQ := bcap.2
    have cutP : pairs i.1 i.2 ⊆ P := by
      rw [P_eq]
      exact rangePairs_subset_ledger (d:=1) (by decide) ij.1 ij.2.2.2.1 (by omega)
    have located : pairTileBit i = b := by
      rw [tiles,localFineTiles_eq] at hi
      exact (mem_filter.mp hi).2
    obtain ⟨p,q⟩ := mem_product.mp (mem_filter.mp hr).1
    apply mem_filter.mpr
    exact ⟨cutP hr,(Prod.ext (bin_log (by omega) p) (bin_log (by omega) q)).trans located⟩
  have priced : (boxWord k J Y b.1 b.2:ℝ)*Y*halfTableVolume n 190 ≤
      (scale:ℝ)*∑ r ∈ (tiles k J Y b).biUnion (fun i => pairs i.1 i.2), SieveMass.pairRefundMass n A J Y r := by
    unfold boxWord
    rw [show (b.1,b.2)=b from Prod.eta b]
    rw [Nat.cast_sum, sum_mul, sum_mul, sum_biUnion (pairedTiles_disjoint (tiles k J Y b)), mul_sum]
    apply sum_le_sum
    intro i hi
    obtain ⟨lo,up,_,order,live⟩ := indices i hi
    have tlo : 191 ≤ pairCutoff i.1 := by unfold pairCutoff rangePairCutoff; omega
    have thi : pairCutoff i.1 ≤ 252 := by unfold pairCutoff rangePairCutoff; omega
    exact credit_word_sound theta root strong np (by decide) lo lo (by omega) ypos jy live
      (lifted_sound (k:=k) theta root width hn height tlo thi)
  exact priced.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub (fun r _ _ =>
    mul_nonneg (le_max_left _ _) (SieveMass.cofactorMass_nonneg ..))) (Nat.cast_nonneg _))

/-- The broadened physical ledger occupies exactly its own selected pair-box region. -/
theorem word_sound (theta : Theta4) (root : ThetaRoot) (strong : StrongTheta) {n A k J Y : ℕ}
    (width : 2*k ≤ 3945) (ypos : 0 < Y) (jy : Y ≤ J)
    (hn : 2^48 ≤ n) (height : 2^(1956+k) ≤ ((n+1)^2-1)^4) :
    (word k J Y:ℝ)*Y*halfTableVolume n 190 ≤ (scale:ℝ)*
      ∑ r ∈ ledgerPairs 190 1957 955 with primePairBit r ∈ boxes,
        SieveMass.pairRefundMass n A J Y r := by
  have sum := sum_le_sum (s := boxes) (fun b hb => box_sound (A:=A) theta root strong width ypos jy hn height b hb)
  rw [←sum_mul,←sum_mul,←Nat.cast_sum,←mul_sum,sum_fibers] at sum
  simpa only [word,region,P_eq] using sum

end
end OppermannP2.AdaptiveD9PhysicalRepriced
