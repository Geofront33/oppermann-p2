import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedFamilyReplay

namespace OppermannP2.HalfJoint.RefinedRows.Row15048

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 15048

def geometry : Geometry := ⟨2670,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-15048-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-15048-fees.bin",12792

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 15176 picked price 2048 12792 = true :=
  refinedCheck% geometry,15176,picked,price,2048,12792

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 12024 (0,0) (275260547561,320352218447) :=
  refinedFeeScan% suffixInput, "joint-refined-15048-fees.bin",12792

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 103910685721 := by
  decide +kernel

theorem word_checked : markWord 16 (height 15176) price = 424294380829 :=
  (word_of_scan (Y:=height 15176) (f:=price) (result:=(275260547561,320352218447))
    (small:=103910685721) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185136002 := by
  decide +kernel

theorem margin :
    grossWord 445185136002 15176 (height 15176) -
      (424294380829 + squareWords 15048 15176 16 (height 15176) Grid.Q) = 725523870 ∧
    424294380829 + squareWords 15048 15176 16 (height 15176) Grid.Q <
      grossWord 445185136002 15176 (height 15176) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 15048 15176 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^15048)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=15176) (picked:=picked) (price:=price)
    (roughWord:=445185136002) (marks:=424294380829) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row15048
