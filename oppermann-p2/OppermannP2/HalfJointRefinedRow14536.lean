import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedFamilyReplay

namespace OppermannP2.HalfJoint.RefinedRows.Row14536

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 14536

def geometry : Geometry := ⟨2798,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-14536-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-14536-fees.bin",12280

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 14664 picked price 2048 12280 = true :=
  refinedCheck% geometry,14664,picked,price,2048,12280

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 11512 (0,0) (273941316618,320030872323) :=
  refinedFeeScan% suffixInput, "joint-refined-14536-fees.bin",12280

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 103317854863 := by
  decide +kernel

theorem word_checked : markWord 16 (height 14664) price = 423380052990 :=
  (word_of_scan (Y:=height 14664) (f:=price) (result:=(273941316618,320030872323))
    (small:=103317854863) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445184898272 := by
  decide +kernel

theorem margin :
    grossWord 445184898272 14664 (height 14664) -
      (423380052990 + squareWords 14536 14664 16 (height 14664) Grid.Q) = 919035935 ∧
    423380052990 + squareWords 14536 14664 16 (height 14664) Grid.Q <
      grossWord 445184898272 14664 (height 14664) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 14536 14664 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^14536)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=14664) (picked:=picked) (price:=price)
    (roughWord:=445184898272) (marks:=423380052990) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row14536
