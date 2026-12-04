import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedFamilyReplay

namespace OppermannP2.HalfJoint.RefinedRows.Row14024

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 14024

def geometry : Geometry := ⟨2926,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-14024-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-14024-fees.bin",11768

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 14152 picked price 2048 11768 = true :=
  refinedCheck% geometry,14152,picked,price,2048,11768

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 11000 (0,0) (272730684306,319705010901) :=
  refinedFeeScan% suffixInput, "joint-refined-14024-fees.bin",11768

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 102701842267 := by
  decide +kernel

theorem word_checked : markWord 16 (height 14152) price = 422438040533 :=
  (word_of_scan (Y:=height 14152) (f:=price) (result:=(272730684306,319705010901))
    (small:=102701842267) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445184368234 := by
  decide +kernel

theorem margin :
    grossWord 445184368234 14152 (height 14152) -
      (422438040533 + squareWords 14024 14152 16 (height 14152) Grid.Q) = 1086547233 ∧
    422438040533 + squareWords 14024 14152 16 (height 14152) Grid.Q <
      grossWord 445184368234 14152 (height 14152) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 14024 14152 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^14024)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=14152) (picked:=picked) (price:=price)
    (roughWord:=445184368234) (marks:=422438040533) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row14024
