import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedFamilyReplay

namespace OppermannP2.HalfJoint.RefinedRows.Row14920

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 14920

def geometry : Geometry := ⟨2702,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-14920-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-14920-fees.bin",12664

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 15048 picked price 2048 12664 = true :=
  refinedCheck% geometry,15048,picked,price,2048,12664

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 11896 (0,0) (274924445897,320269625541) :=
  refinedFeeScan% suffixInput, "joint-refined-14920-fees.bin",12664

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 103764942983 := by
  decide +kernel

theorem word_checked : markWord 16 (height 15048) price = 424066006751 :=
  (word_of_scan (Y:=height 15048) (f:=price) (result:=(274924445897,320269625541))
    (small:=103764942983) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185093196 := by
  decide +kernel

theorem margin :
    grossWord 445185093196 15048 (height 15048) -
      (424066006751 + squareWords 14920 15048 16 (height 15048) Grid.Q) = 778411911 ∧
    424066006751 + squareWords 14920 15048 16 (height 15048) Grid.Q <
      grossWord 445185093196 15048 (height 15048) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 14920 15048 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^14920)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=15048) (picked:=picked) (price:=price)
    (roughWord:=445185093196) (marks:=424066006751) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row14920
