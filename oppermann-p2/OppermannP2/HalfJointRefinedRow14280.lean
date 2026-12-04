import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedFamilyReplay

namespace OppermannP2.HalfJoint.RefinedRows.Row14280

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 14280

def geometry : Geometry := ⟨2862,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-14280-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-14280-fees.bin",12024

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 14408 picked price 2048 12024 = true :=
  refinedCheck% geometry,14408,picked,price,2048,12024

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 11256 (0,0) (273317471374,319868747798) :=
  refinedFeeScan% suffixInput, "joint-refined-14280-fees.bin",12024

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 103012335500 := by
  decide +kernel

theorem word_checked : markWord 16 (height 14408) price = 422912337764 :=
  (word_of_scan (Y:=height 14408) (f:=price) (result:=(273317471374,319868747798))
    (small:=103012335500) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445184685406 := by
  decide +kernel

theorem margin :
    grossWord 445184685406 14408 (height 14408) -
      (422912337764 + squareWords 14280 14408 16 (height 14408) Grid.Q) = 1006590085 ∧
    422912337764 + squareWords 14280 14408 16 (height 14408) Grid.Q <
      grossWord 445184685406 14408 (height 14408) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 14280 14408 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^14280)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=14408) (picked:=picked) (price:=price)
    (roughWord:=445184685406) (marks:=422912337764) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row14280
