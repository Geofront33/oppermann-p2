import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedFamilyReplay

namespace OppermannP2.HalfJoint.RefinedRows.Row13768

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 13768

def geometry : Geometry := ⟨2990,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-13768-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-13768-fees.bin",11512

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 13896 picked price 2048 11512 = true :=
  refinedCheck% geometry,13896,picked,price,2048,11512

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 10744 (0,0) (272193292935,319538890090) :=
  refinedFeeScan% suffixInput, "joint-refined-13768-fees.bin",11512

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 102387572072 := by
  decide +kernel

theorem word_checked : markWord 16 (height 13896) price = 421957588075 :=
  (word_of_scan (Y:=height 13896) (f:=price) (result:=(272193292935,319538890090))
    (small:=102387572072) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445183896901 := by
  decide +kernel

theorem margin :
    grossWord 445183896901 13896 (height 13896) -
      (421957588075 + squareWords 13768 13896 16 (height 13896) Grid.Q) = 1157634502 ∧
    421957588075 + squareWords 13768 13896 16 (height 13896) Grid.Q <
      grossWord 445183896901 13896 (height 13896) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 13768 13896 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^13768)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=13896) (picked:=picked) (price:=price)
    (roughWord:=445183896901) (marks:=421957588075) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row13768
