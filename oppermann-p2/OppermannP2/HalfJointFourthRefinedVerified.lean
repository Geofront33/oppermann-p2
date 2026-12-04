import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointFourthRefinedQuotes

namespace OppermannP2.HalfJoint.FourthRefined

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 13384

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 10360 (0,0) (271512909818,319279809165) :=
  refinedFeeScan% suffixInput, "joint-13384-refined-fees.bin",11128

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 101912674567 := by
  decide +kernel

theorem word_checked : markWord 16 (height 13512) price = 421223531842 :=
  (word_of_scan (Y:=height 13512) (f:=price) (result:=(271512909818,319279809165))
    (small:=101912674567) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445182732926 := by
  decide +kernel

theorem margin :
    grossWord 445182732926 13512 (height 13512) -
      (421223531842 + squareWords 13384 13512 16 (height 13512) Grid.Q) = 1247416943 ∧
    421223531842 + squareWords 13384 13512 16 (height 13512) Grid.Q <
      grossWord 445182732926 13512 (height 13512) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 13384 13512 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^13384)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=13512) (picked:=picked) (price:=price)
    (roughWord:=445182732926) (marks:=421223531842) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.FourthRefined
