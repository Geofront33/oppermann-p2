import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedFamilyReplay

namespace OppermannP2.HalfJoint.RefinedRows.Row14664

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 14664

def geometry : Geometry := ⟨2766,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-14664-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-14664-fees.bin",12408

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 14792 picked price 2048 12408 = true :=
  refinedCheck% geometry,14792,picked,price,2048,12408

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 11640 (0,0) (274263840790,320108897687) :=
  refinedFeeScan% suffixInput, "joint-refined-14664-fees.bin",12408

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 103468462363 := by
  decide +kernel

theorem word_checked : markWord 16 (height 14792) price = 423608722735 :=
  (word_of_scan (Y:=height 14792) (f:=price) (result:=(274263840790,320108897687))
    (small:=103468462363) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445184976679 := by
  decide +kernel

theorem margin :
    grossWord 445184976679 14792 (height 14792) -
      (423608722735 + squareWords 14664 14792 16 (height 14792) Grid.Q) = 875373405 ∧
    423608722735 + squareWords 14664 14792 16 (height 14792) Grid.Q <
      grossWord 445184976679 14792 (height 14792) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 14664 14792 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^14664)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=14792) (picked:=picked) (price:=price)
    (roughWord:=445184976679) (marks:=423608722735) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row14664
