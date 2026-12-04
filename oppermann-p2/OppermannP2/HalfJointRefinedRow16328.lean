import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedFamilyReplay

namespace OppermannP2.HalfJoint.RefinedRows.Row16328

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 16328

def geometry : Geometry := ⟨2350,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-16328-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-16328-fees.bin",14072

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 16456 picked price 2048 14072 = true :=
  refinedCheck% geometry,16456,picked,price,2048,14072

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 13304 (0,0) (278658972484,321146161261) :=
  refinedFeeScan% suffixInput, "joint-refined-16328-fees.bin",14072

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 105269331029 := by
  decide +kernel

theorem word_checked : markWord 16 (height 16456) price = 426447357568 :=
  (word_of_scan (Y:=height 16456) (f:=price) (result:=(278658972484,321146161261))
    (small:=105269331029) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185300193 := by
  decide +kernel

theorem margin :
    grossWord 445185300193 16456 (height 16456) -
      (426447357568 + squareWords 16328 16456 16 (height 16456) Grid.Q) = 173914130 ∧
    426447357568 + squareWords 16328 16456 16 (height 16456) Grid.Q <
      grossWord 445185300193 16456 (height 16456) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 16328 16456 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^16328)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=16456) (picked:=picked) (price:=price)
    (roughWord:=445185300193) (marks:=426447357568) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row16328
