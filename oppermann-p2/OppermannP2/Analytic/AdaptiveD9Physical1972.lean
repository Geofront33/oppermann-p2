import OppermannP2.Analytic.AdaptiveD9SharpFinePair
import OppermannP2.Analytic.AdaptiveD9PhysicalLift
import OppermannP2.Analytic.AdaptiveD9RefundByBox

/-! Read the shifted physical pair rows using the sharper sixteenth-bit
reciprocal lower bounds. Two previously unused physical boxes are included. -/

namespace OppermannP2.AdaptiveD9Physical1972

open Finset LegendreP2 FineD9
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open HalfTable (Bounds scale halfTableVolume quarterPrefix)
open HalfTable.Packed.FirstD9Pairs (lifted lifted_sound)
open AdaptivePairLedger (physicalBoxes analyticBoxes bit disjoint_boxes)
open AdaptiveD9SharpMass (StrongTheta)
open AdaptiveD9SharpFinePair (creditWord credit_word_sound)
open private sum_on_physical from OppermannP2.Analytic.AdaptivePairLedgerData
open private P P_eq fiber region sum_fibers from OppermannP2.Analytic.AdaptiveD9RefundByBox
open private bin_log from OppermannP2.D9PairBoxes
open private rangePairs_subset_ledger from OppermannP2.D9Ledger

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

noncomputable section

attribute [local irreducible] P Nat.primesBelow

def boxes : Finset (ℕ×ℕ) := insert (62,64) (insert (62,65) physicalBoxes)

private theorem not_analytic {q : ℕ} : (62,q) ∉ analyticBoxes := by
  intro h
  obtain ⟨i,_,eq⟩ := mem_image.mp h
  have pmax := (AdaptivePairCandidates.all_checked i.isLt).2.1
  have hp : (AdaptivePairCandidates.entry i).p = 62 := congrArg Prod.fst eq
  omega

theorem disjoint : Disjoint analyticBoxes boxes := by
  apply disjoint_left.mpr
  intro b ha hb
  rcases mem_insert.mp hb with rfl | hb
  · exact not_analytic ha
  rcases mem_insert.mp hb with rfl | hb
  · exact not_analytic ha
  exact disjoint_left.mp disjoint_boxes ha hb

private theorem bounds {b : ℕ×ℕ} (h : b ∈ boxes) : b.1 ≤ 62 ∧ b.2 ≤ 65 := by
  rcases mem_insert.mp h with rfl | h
  · decide
  rcases mem_insert.mp h with rfl | h
  · decide
  rcases mem_union.mp h with h | h
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have h := (mem_Icc.mp hi).2
    exact ⟨h,h.trans (by decide)⟩
  · obtain rfl := mem_singleton.mp h
    decide

private def tiles (b : ℕ×ℕ) := localFineTiles (32+3945) 0 190 1973 966 252 b

def boxWord (p q : ℕ) : ℕ :=
  ∑ i ∈ tiles (p,q), creditWord (lifted 16 (pairCutoff i.1)) 0 190 1973 966 i.1 i.2

def word : ℕ := ∑ b ∈ boxes, boxWord b.1 b.2

private theorem box_sound (theta : Theta4) (root : ThetaRoot) (strong : StrongTheta) {n A : ℕ}
    (hn : 2^48 ≤ n) (height : 2^1972 ≤ ((n+1)^2-1)^4) (b : ℕ×ℕ) (hb : b∈boxes) :
    (boxWord b.1 b.2:ℝ)*966*halfTableVolume n 190 ≤ (scale:ℝ)*∑ r ∈ fiber b,
      SieveMass.pairRefundMass n A 1973 966 r := by
  have bcap := bounds hb
  have np : 2 ≤ n := (by decide : 2 ≤ (2:ℕ)^48).trans hn
  have indices (i : ℕ×ℕ) (hi : i∈tiles b) :
      760 ≤ i.1 ∧ i.1 < 1008 ∧ i.2 < 16*(b.2+1) ∧ i.1 ≤ i.2 ∧ pairAddress 0 i.1 i.2 < 32+3945 := by
    have h := mem_filter.mp hi
    have ⟨p,q⟩ := mem_product.mp h.1
    have pi := mem_Ico.mp p
    have qi := mem_Ico.mp q
    exact ⟨by omega,by omega,by omega,h.2.1,h.2.2.1⟩
  have sub : (tiles b).biUnion (fun i => pairs i.1 i.2) ⊆ fiber b := by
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
  have priced : (boxWord b.1 b.2:ℝ)*966*halfTableVolume n 190 ≤
      (scale:ℝ)*∑ r ∈ (tiles b).biUnion (fun i => pairs i.1 i.2), SieveMass.pairRefundMass n A 1973 966 r := by
    unfold boxWord
    rw [show (b.1,b.2)=b from Prod.eta b]
    rw [Nat.cast_sum, sum_mul, sum_mul, sum_biUnion (pairedTiles_disjoint (tiles b)), mul_sum]
    apply sum_le_sum
    intro i hi
    obtain ⟨lo,up,_,order,live⟩ := indices i hi
    have tlo : 191 ≤ pairCutoff i.1 := by unfold pairCutoff rangePairCutoff; omega
    have thi : pairCutoff i.1 ≤ 252 := by unfold pairCutoff rangePairCutoff; omega
    exact credit_word_sound theta root strong np (by decide) lo lo (by omega) (by decide) (by decide) live
      (lifted_sound (k:=16) theta root (by decide) hn height tlo thi)
  exact priced.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub (fun r _ _ =>
    mul_nonneg (le_max_left _ _) (SieveMass.cofactorMass_nonneg ..))) (Nat.cast_nonneg _))

/-- The broadened physical ledger occupies exactly its own selected pair-box region. -/
theorem word_sound (theta : Theta4) (root : ThetaRoot) (strong : StrongTheta) {n A : ℕ}
    (hn : 2^48 ≤ n) (height : 2^1972 ≤ ((n+1)^2-1)^4) :
    (word:ℝ)*966*halfTableVolume n 190 ≤ (scale:ℝ)*
      ∑ r ∈ ledgerPairs 190 1957 955 with primePairBit r ∈ boxes,
        SieveMass.pairRefundMass n A 1973 966 r := by
  have sum := sum_le_sum (s := boxes) (fun b hb => box_sound (A:=A) theta root strong hn height b hb)
  rw [←sum_mul,←sum_mul,←Nat.cast_sum,←mul_sum,sum_fibers] at sum
  simpa only [word,region,P_eq] using sum

private theorem physical47 : boxWord 47 47 = 276656102 := rfl
private theorem physical48 : boxWord 48 48 = 1028676175 := rfl
private theorem physical49 : boxWord 49 49 = 925902122 := rfl
private theorem physical50 : boxWord 50 50 = 829859990 := rfl
private theorem physical51 : boxWord 51 51 = 739928515 := rfl
private theorem physical52 : boxWord 52 52 = 655546353 := rfl
private theorem physical53 : boxWord 53 53 = 576204915 := rfl
private theorem physical54 : boxWord 54 54 = 501442084 := rfl
private theorem physical55 : boxWord 55 55 = 430836050 := rfl
private theorem physical56 : boxWord 56 56 = 364000196 := rfl
private theorem physical57 : boxWord 57 57 = 300579169 := rfl
private theorem physical58 : boxWord 58 58 = 240244488 := rfl
private theorem physical59 : boxWord 59 59 = 182690899 := rfl
private theorem physical60 : boxWord 60 60 = 127633517 := rfl
private theorem physical61 : boxWord 61 61 = 74804302 := rfl
private theorem physical62 : boxWord 62 62 = 23952868 := rfl
private theorem physical62_63 : boxWord 62 63 = 18614841 := rfl
private theorem physical62_64 : boxWord 62 64 = 5356416 := rfl
private theorem physical62_65 : boxWord 62 65 = 204475 := rfl

private def physicalData (p : ℕ) : ℕ :=
  (#[276656102, 1028676175, 925902122, 829859990, 739928515, 655546353, 576204915, 501442084,
     430836050, 364000196, 300579169, 240244488, 182690899, 127633517, 74804302, 23952868] : Array ℕ)[p-47]?.getD 0

private theorem physicalDiagonal {p : ℕ} (hp : p∈Icc 47 62) : boxWord p p = physicalData p := by
  obtain ⟨lo, hi⟩ := mem_Icc.mp hp
  interval_cases p
  · exact physical47
  · exact physical48
  · exact physical49
  · exact physical50
  · exact physical51
  · exact physical52
  · exact physical53
  · exact physical54
  · exact physical55
  · exact physical56
  · exact physical57
  · exact physical58
  · exact physical59
  · exact physical60
  · exact physical61
  · exact physical62

private theorem physicalSum : (∑ p ∈ Icc 47 62, physicalData p) + 18614841 = 7297572586 := by
  decide +kernel

private theorem oldBoxesWord : (∑ b ∈ physicalBoxes, boxWord b.1 b.2) = 7297572586 :=
  (sum_on_physical boxWord).trans
    ((congrArg₂ (·+·) (sum_congr rfl (fun _ hp => physicalDiagonal hp)) physical62_63).trans physicalSum)

private theorem extra65 : (62,65) ∉ physicalBoxes := by decide +kernel
private theorem extra64 : (62,64) ∉ insert (62,65) physicalBoxes := by decide +kernel

theorem readout : word = 7303133477 := by
  unfold word boxes
  rw [sum_insert extra64,sum_insert extra65,oldBoxesWord,physical62_64,physical62_65]
  decide

theorem region_sound (theta : Theta4) (root : ThetaRoot) (strong : StrongTheta) {n A : ℕ}
    (hn : 2^48 ≤ n) (height : 2^1972 ≤ ((n+1)^2-1)^4) :
    (7303133477:ℝ)*966*halfTableVolume n 190 ≤ (scale:ℝ)*
      ∑ r ∈ ledgerPairs 190 1957 955 with primePairBit r ∈ boxes,
        SieveMass.pairRefundMass n A 1973 966 r := by
  simpa only [readout,Nat.cast_ofNat] using word_sound (A:=A) theta root strong hn height

end
end OppermannP2.AdaptiveD9Physical1972
