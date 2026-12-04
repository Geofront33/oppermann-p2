import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedFamilyReplay

namespace OppermannP2.HalfJoint.RefinedRows.Row13896

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 13896

def geometry : Geometry := ⟨2958,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-13896-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-13896-fees.bin",11640

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 14024 picked price 2048 11640 = true :=
  refinedCheck% geometry,14024,picked,price,2048,11640

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 10872 (0,0) (272454953188,319619453209) :=
  refinedFeeScan% suffixInput, "joint-refined-13896-fees.bin",11640

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 102545090368 := by
  decide +kernel

theorem word_checked : markWord 16 (height 14024) price = 422195699412 :=
  (word_of_scan (Y:=height 14024) (f:=price) (result:=(272454953188,319619453209))
    (small:=102545090368) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445184155750 := by
  decide +kernel

theorem margin :
    grossWord 445184155750 14024 (height 14024) -
      (422195699412 + squareWords 13896 14024 16 (height 14024) Grid.Q) = 1126139123 ∧
    422195699412 + squareWords 13896 14024 16 (height 14024) Grid.Q <
      grossWord 445184155750 14024 (height 14024) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 13896 14024 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^13896)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=14024) (picked:=picked) (price:=price)
    (roughWord:=445184155750) (marks:=422195699412) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row13896
