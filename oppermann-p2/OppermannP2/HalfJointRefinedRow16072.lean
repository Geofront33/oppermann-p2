import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedFamilyReplay

namespace OppermannP2.HalfJoint.RefinedRows.Row16072

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 16072

def geometry : Geometry := ⟨2414,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-16072-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-16072-fees.bin",13816

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 16200 picked price 2048 13816 = true :=
  refinedCheck% geometry,16200,picked,price,2048,13816

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 13048 (0,0) (277987210497,320988450852) :=
  refinedFeeScan% suffixInput, "joint-refined-16072-fees.bin",13816

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 105012192309 := by
  decide +kernel

theorem word_checked : markWord 16 (height 16200) price = 426032431622 :=
  (word_of_scan (Y:=height 16200) (f:=price) (result:=(277987210497,320988450852))
    (small:=105012192309) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185288036 := by
  decide +kernel

theorem margin :
    grossWord 445185288036 16200 (height 16200) -
      (426032431622 + squareWords 16072 16200 16 (height 16200) Grid.Q) = 289257610 ∧
    426032431622 + squareWords 16072 16200 16 (height 16200) Grid.Q <
      grossWord 445185288036 16200 (height 16200) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 16072 16200 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^16072)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=16200) (picked:=picked) (price:=price)
    (roughWord:=445185288036) (marks:=426032431622) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row16072
