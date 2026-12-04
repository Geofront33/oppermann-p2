import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedFamilyReplay

namespace OppermannP2.HalfJoint.RefinedRows.Row15432

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 15432

def geometry : Geometry := ⟨2574,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-15432-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-15432-fees.bin",13176

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 15560 picked price 2048 13176 = true :=
  refinedCheck% geometry,15560,picked,price,2048,13176

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 12408 (0,0) (276281836535,320589339766) :=
  refinedFeeScan% suffixInput, "joint-refined-15432-fees.bin",13176

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 104337381669 := by
  decide +kernel

theorem word_checked : markWord 16 (height 15560) price = 424958314882 :=
  (word_of_scan (Y:=height 15560) (f:=price) (result:=(276281836535,320589339766))
    (small:=104337381669) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185222697 := by
  decide +kernel

theorem margin :
    grossWord 445185222697 15560 (height 15560) -
      (424958314882 + squareWords 15432 15560 16 (height 15560) Grid.Q) = 570307122 ∧
    424958314882 + squareWords 15432 15560 16 (height 15560) Grid.Q <
      grossWord 445185222697 15560 (height 15560) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 15432 15560 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^15432)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=15560) (picked:=picked) (price:=price)
    (roughWord:=445185222697) (marks:=424958314882) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row15432
