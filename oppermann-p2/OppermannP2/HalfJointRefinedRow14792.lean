import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedFamilyReplay

namespace OppermannP2.HalfJoint.RefinedRows.Row14792

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 14792

def geometry : Geometry := ⟨2734,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-14792-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-14792-fees.bin",12536

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 14920 picked price 2048 12536 = true :=
  refinedCheck% geometry,14920,picked,price,2048,12536

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 11768 (0,0) (274591894825,320191916439) :=
  refinedFeeScan% suffixInput, "joint-refined-14792-fees.bin",12536

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 103617515573 := by
  decide +kernel

theorem word_checked : markWord 16 (height 14920) price = 423840832211 :=
  (word_of_scan (Y:=height 14920) (f:=price) (result:=(274591894825,320191916439))
    (small:=103617515573) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185040793 := by
  decide +kernel

theorem margin :
    grossWord 445185040793 14920 (height 14920) -
      (423840832211 + squareWords 14792 14920 16 (height 14920) Grid.Q) = 825011620 ∧
    423840832211 + squareWords 14792 14920 16 (height 14920) Grid.Q <
      grossWord 445185040793 14920 (height 14920) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 14792 14920 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^14792)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=14920) (picked:=picked) (price:=price)
    (roughWord:=445185040793) (marks:=423840832211) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row14792
