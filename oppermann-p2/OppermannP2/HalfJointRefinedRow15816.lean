import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedFamilyReplay

namespace OppermannP2.HalfJoint.RefinedRows.Row15816

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 15816

def geometry : Geometry := ⟨2478,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-15816-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-15816-fees.bin",13560

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 15944 picked price 2048 13560 = true :=
  refinedCheck% geometry,15944,picked,price,2048,13560

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 12792 (0,0) (277307911743,320830122516) :=
  refinedFeeScan% suffixInput, "joint-refined-15816-fees.bin",13560

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 104747768936 := by
  decide +kernel

theorem word_checked : markWord 16 (height 15944) price = 425609602233 :=
  (word_of_scan (Y:=height 15944) (f:=price) (result:=(277307911743,320830122516))
    (small:=104747768936) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185269576 := by
  decide +kernel

theorem margin :
    grossWord 445185269576 15944 (height 15944) -
      (425609602233 + squareWords 15816 15944 16 (height 15944) Grid.Q) = 402671476 ∧
    425609602233 + squareWords 15816 15944 16 (height 15944) Grid.Q <
      grossWord 445185269576 15944 (height 15944) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 15816 15944 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^15816)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=15944) (picked:=picked) (price:=price)
    (roughWord:=445185269576) (marks:=425609602233) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row15816
