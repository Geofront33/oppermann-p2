import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedFamilyReplay

namespace OppermannP2.HalfJoint.RefinedRows.Row15688

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 15688

def geometry : Geometry := ⟨2510,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-15688-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-15688-fees.bin",13432

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 15816 picked price 2048 13432 = true :=
  refinedCheck% geometry,15816,picked,price,2048,13432

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 12664 (0,0) (276966364218,320748503908) :=
  refinedFeeScan% suffixInput, "joint-refined-15688-fees.bin",13432

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 104612806421 := by
  decide +kernel

theorem word_checked : markWord 16 (height 15816) price = 425392982054 :=
  (word_of_scan (Y:=height 15816) (f:=price) (result:=(276966364218,320748503908))
    (small:=104612806421) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185257036 := by
  decide +kernel

theorem margin :
    grossWord 445185257036 15816 (height 15816) -
      (425392982054 + squareWords 15688 15816 16 (height 15816) Grid.Q) = 460743259 ∧
    425392982054 + squareWords 15688 15816 16 (height 15816) Grid.Q <
      grossWord 445185257036 15816 (height 15816) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 15688 15816 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^15688)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=15816) (picked:=picked) (price:=price)
    (roughWord:=445185257036) (marks:=425392982054) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row15688
