import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedFamilyReplay

namespace OppermannP2.HalfJoint.RefinedRows.Row13640

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 13640

def geometry : Geometry := ⟨3022,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-13640-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-13640-fees.bin",11384

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 13768 picked price 2048 11384 = true :=
  refinedCheck% geometry,13768,picked,price,2048,11384

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 10616 (0,0) (271947631009,319451690861) :=
  refinedFeeScan% suffixInput, "joint-refined-13640-fees.bin",11384

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 102229497789 := by
  decide +kernel

theorem word_checked : markWord 16 (height 13768) price = 421712286471 :=
  (word_of_scan (Y:=height 13768) (f:=price) (result:=(271947631009,319451690861))
    (small:=102229497789) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445183581823 := by
  decide +kernel

theorem margin :
    grossWord 445183581823 13768 (height 13768) -
      (421712286471 + squareWords 13640 13768 16 (height 13768) Grid.Q) = 1192333780 ∧
    421712286471 + squareWords 13640 13768 16 (height 13768) Grid.Q <
      grossWord 445183581823 13768 (height 13768) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 13640 13768 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^13640)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=13768) (picked:=picked) (price:=price)
    (roughWord:=445183581823) (marks:=421712286471) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row13640
