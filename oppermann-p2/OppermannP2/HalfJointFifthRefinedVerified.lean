import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointFifthRefinedQuotes

namespace OppermannP2.HalfJoint.FifthRefined

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 13512

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 10488 (0,0) (271720071808,319369314656) :=
  refinedFeeScan% suffixInput, "joint-13512-refined-fees.bin",11256

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 102071107683 := by
  decide +kernel

theorem word_checked : markWord 16 (height 13640) price = 421471494138 :=
  (word_of_scan (Y:=height 13640) (f:=price) (result:=(271720071808,319369314656))
    (small:=102071107683) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445183198598 := by
  decide +kernel

theorem margin :
    grossWord 445183198598 13640 (height 13640) -
      (421471494138 + squareWords 13512 13640 16 (height 13640) Grid.Q) = 1218410616 ∧
    421471494138 + squareWords 13512 13640 16 (height 13640) Grid.Q <
      grossWord 445183198598 13640 (height 13640) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 13512 13640 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^13512)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=13640) (picked:=picked) (price:=price)
    (roughWord:=445183198598) (marks:=421471494138) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.FifthRefined
