import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedFamilyReplay

namespace OppermannP2.HalfJoint.RefinedRows.Row14152

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 14152

def geometry : Geometry := ⟨2894,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-14152-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-14152-fees.bin",11896

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 14280 picked price 2048 11896 = true :=
  refinedCheck% geometry,14280,picked,price,2048,11896

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 11128 (0,0) (273018726254,319784347139) :=
  refinedFeeScan% suffixInput, "joint-refined-14152-fees.bin",11896

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 102857643921 := by
  decide +kernel

theorem word_checked : markWord 16 (height 14280) price = 422673211363 :=
  (word_of_scan (Y:=height 14280) (f:=price) (result:=(273018726254,319784347139))
    (small:=102857643921) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445184542536 := by
  decide +kernel

theorem margin :
    grossWord 445184542536 14280 (height 14280) -
      (422673211363 + squareWords 14152 14280 16 (height 14280) Grid.Q) = 1050369885 ∧
    422673211363 + squareWords 14152 14280 16 (height 14280) Grid.Q <
      grossWord 445184542536 14280 (height 14280) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 14152 14280 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^14152)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=14280) (picked:=picked) (price:=price)
    (roughWord:=445184542536) (marks:=422673211363) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row14152
