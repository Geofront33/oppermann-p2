import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedFamilyReplay

namespace OppermannP2.HalfJoint.RefinedRows.Row16456

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 16456

def geometry : Geometry := ⟨2318,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-16456-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-16456-fees.bin",14200

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 16584 picked price 2048 14200 = true :=
  refinedCheck% geometry,16584,picked,price,2048,14200

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 13432 (0,0) (278991282039,321222737311) :=
  refinedFeeScan% suffixInput, "joint-refined-16456-fees.bin",14200

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 105395200993 := by
  decide +kernel

theorem word_checked : markWord 16 (height 16584) price = 426649841583 :=
  (word_of_scan (Y:=height 16584) (f:=price) (result:=(278991282039,321222737311))
    (small:=105395200993) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185304604 := by
  decide +kernel

theorem margin :
    grossWord 445185304604 16584 (height 16584) -
      (426649841583 + squareWords 16456 16584 16 (height 16584) Grid.Q) = 117679768 ∧
    426649841583 + squareWords 16456 16584 16 (height 16584) Grid.Q <
      grossWord 445185304604 16584 (height 16584) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 16456 16584 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^16456)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=16584) (picked:=picked) (price:=price)
    (roughWord:=445185304604) (marks:=426649841583) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row16456
