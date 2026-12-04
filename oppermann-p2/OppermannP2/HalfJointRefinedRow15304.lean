import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedFamilyReplay

namespace OppermannP2.HalfJoint.RefinedRows.Row15304

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 15304

def geometry : Geometry := ⟨2606,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-15304-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-15304-fees.bin",13048

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 15432 picked price 2048 13048 = true :=
  refinedCheck% geometry,15432,picked,price,2048,13048

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 12280 (0,0) (275940004930,320511976483) :=
  refinedFeeScan% suffixInput, "joint-refined-15304-fees.bin",13048

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 104196937642 := by
  decide +kernel

theorem word_checked : markWord 16 (height 15432) price = 424740468483 :=
  (word_of_scan (Y:=height 15432) (f:=price) (result:=(275940004930,320511976483))
    (small:=104196937642) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185199457 := by
  decide +kernel

theorem margin :
    grossWord 445185199457 15432 (height 15432) -
      (424740468483 + squareWords 15304 15432 16 (height 15432) Grid.Q) = 621461677 ∧
    424740468483 + squareWords 15304 15432 16 (height 15432) Grid.Q <
      grossWord 445185199457 15432 (height 15432) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 15304 15432 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^15304)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=15432) (picked:=picked) (price:=price)
    (roughWord:=445185199457) (marks:=424740468483) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row15304
