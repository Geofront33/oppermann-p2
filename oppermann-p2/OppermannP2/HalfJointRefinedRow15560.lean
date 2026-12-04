import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedFamilyReplay

namespace OppermannP2.HalfJoint.RefinedRows.Row15560

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 15560

def geometry : Geometry := ⟨2542,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-15560-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-15560-fees.bin",13304

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 15688 picked price 2048 13304 = true :=
  refinedCheck% geometry,15688,picked,price,2048,13304

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 12536 (0,0) (276624159219,320671277426) :=
  refinedFeeScan% suffixInput, "joint-refined-15560-fees.bin",13304

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 104476008721 := by
  decide +kernel

theorem word_checked : markWord 16 (height 15688) price = 425178918740 :=
  (word_of_scan (Y:=height 15688) (f:=price) (result:=(276624159219,320671277426))
    (small:=104476008721) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185241627 := by
  decide +kernel

theorem margin :
    grossWord 445185241627 15688 (height 15688) -
      (425178918740 + squareWords 15560 15688 16 (height 15688) Grid.Q) = 513611794 ∧
    425178918740 + squareWords 15560 15688 16 (height 15688) Grid.Q <
      grossWord 445185241627 15688 (height 15688) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 15560 15688 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^15560)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=15688) (picked:=picked) (price:=price)
    (roughWord:=445185241627) (marks:=425178918740) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row15560
