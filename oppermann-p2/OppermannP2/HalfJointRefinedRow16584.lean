import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedFamilyReplay

namespace OppermannP2.HalfJoint.RefinedRows.Row16584

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 16584

def geometry : Geometry := ⟨2286,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-16584-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-16584-fees.bin",14328

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 16712 picked price 2048 14328 = true :=
  refinedCheck% geometry,16712,picked,price,2048,14328

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 13560 (0,0) (279320898273,321303123493) :=
  refinedFeeScan% suffixInput, "joint-refined-16584-fees.bin",14328

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 105519294306 := by
  decide +kernel

theorem word_checked : markWord 16 (height 16712) price = 426854358770 :=
  (word_of_scan (Y:=height 16712) (f:=price) (result:=(279320898273,321303123493))
    (small:=105519294306) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185308167 := by
  decide +kernel

theorem margin :
    grossWord 445185308167 16712 (height 16712) -
      (426854358770 + squareWords 16584 16712 16 (height 16712) Grid.Q) = 57125221 ∧
    426854358770 + squareWords 16584 16712 16 (height 16712) Grid.Q <
      grossWord 445185308167 16712 (height 16712) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 16584 16712 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^16584)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=16712) (picked:=picked) (price:=price)
    (roughWord:=445185308167) (marks:=426854358770) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row16584
