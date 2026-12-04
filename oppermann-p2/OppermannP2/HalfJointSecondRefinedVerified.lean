import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointSecondRefinedQuotes
import OppermannP2.HalfJointFirstClampedRefinedVerified

namespace OppermannP2.HalfJoint.SecondRefined

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 14000

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 10104 (0,0) (271170019307,319102117172) :=
  refinedFeeScan% suffixInput, "joint-second-refined-fees.bin",10872

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 101596955517 := by
  decide +kernel

theorem word_checked : markWord 16 (height 13256) price = 420730081589 :=
  (word_of_scan (Y:=height 13256) (f:=price) (result:=(271170019307,319102117172))
    (small:=101596955517) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445181482100 := by
  decide +kernel

theorem margin :
    grossWord 445181482100 13256 (height 13256) -
      (420730081589 + squareWords 13128 13256 16 (height 13256) Grid.Q) = 1289660638 ∧
    420730081589 + squareWords 13128 13256 16 (height 13256) Grid.Q <
      grossWord 445181482100 13256 (height 13256) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 13128 13256 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^13128)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=13256) (picked:=picked) (price:=price)
    (roughWord:=445181482100) (marks:=420730081589) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

theorem two_rows (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 13000 13256 n) : HoldsAt n := by
  by_cases below : (n+1)^128 ≤ 2^13128
  · exact FirstClamped.Refined.certified theta root ⟨row.1,below⟩
  · exact certified theta root ⟨(lt_of_not_ge below).le,row.2⟩

#print axioms certified
#print axioms two_rows

end OppermannP2.HalfJoint.SecondRefined
