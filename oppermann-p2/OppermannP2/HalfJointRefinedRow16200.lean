import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedFamilyReplay

namespace OppermannP2.HalfJoint.RefinedRows.Row16200

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 16200

def geometry : Geometry := ⟨2382,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-16200-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-16200-fees.bin",13944

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 16328 picked price 2048 13944 = true :=
  refinedCheck% geometry,16328,picked,price,2048,13944

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 13176 (0,0) (278324193992,321065303861) :=
  refinedFeeScan% suffixInput, "joint-refined-16200-fees.bin",13944

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 105141666555 := by
  decide +kernel

theorem word_checked : markWord 16 (height 16328) price = 426238797412 :=
  (word_of_scan (Y:=height 16328) (f:=price) (result:=(278324193992,321065303861))
    (small:=105141666555) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185294756 := by
  decide +kernel

theorem margin :
    grossWord 445185294756 16328 (height 16328) -
      (426238797412 + squareWords 16200 16328 16 (height 16328) Grid.Q) = 233882541 ∧
    426238797412 + squareWords 16200 16328 16 (height 16328) Grid.Q <
      grossWord 445185294756 16328 (height 16328) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 16200 16328 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^16200)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=16328) (picked:=picked) (price:=price)
    (roughWord:=445185294756) (marks:=426238797412) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row16200
