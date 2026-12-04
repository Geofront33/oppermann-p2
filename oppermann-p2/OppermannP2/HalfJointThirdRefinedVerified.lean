import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointThirdRefinedQuotes

namespace OppermannP2.HalfJoint.ThirdRefined

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 13256

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 10232 (0,0) (271328648126,319194821550) :=
  refinedFeeScan% suffixInput, "joint-13256-refined-fees.bin",11000

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 101754507474 := by
  decide +kernel

theorem word_checked : markWord 16 (height 13384) price = 420980356063 :=
  (word_of_scan (Y:=height 13384) (f:=price) (result:=(271328648126,319194821550))
    (small:=101754507474) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445182167631 := by
  decide +kernel

theorem margin :
    grossWord 445182167631 13384 (height 13384) -
      (420980356063 + squareWords 13256 13384 16 (height 13384) Grid.Q) = 1267255511 ∧
    420980356063 + squareWords 13256 13384 16 (height 13384) Grid.Q <
      grossWord 445182167631 13384 (height 13384) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 13256 13384 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^13256)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=13384) (picked:=picked) (price:=price)
    (roughWord:=445182167631) (marks:=420980356063) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.ThirdRefined
