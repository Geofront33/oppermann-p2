import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedFamilyReplay

namespace OppermannP2.HalfJoint.RefinedRows.Row14408

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 14408

def geometry : Geometry := ⟨2830,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-14408-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-14408-fees.bin",12152

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 14536 picked price 2048 12152 = true :=
  refinedCheck% geometry,14536,picked,price,2048,12152

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 11384 (0,0) (273625449764,319947279201) :=
  refinedFeeScan% suffixInput, "joint-refined-14408-fees.bin",12152

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 103165778785 := by
  decide +kernel

theorem word_checked : markWord 16 (height 14536) price = 423144347670 :=
  (word_of_scan (Y:=height 14536) (f:=price) (result:=(273625449764,319947279201))
    (small:=103165778785) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445184802446 := by
  decide +kernel

theorem margin :
    grossWord 445184802446 14536 (height 14536) -
      (423144347670 + squareWords 14408 14536 16 (height 14536) Grid.Q) = 966383518 ∧
    423144347670 + squareWords 14408 14536 16 (height 14536) Grid.Q <
      grossWord 445184802446 14536 (height 14536) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 14408 14536 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^14408)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=14536) (picked:=picked) (price:=price)
    (roughWord:=445184802446) (marks:=423144347670) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row14408
