import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedFamilyReplay

namespace OppermannP2.HalfJoint.RefinedRows.Row15176

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 15176

def geometry : Geometry := ⟨2638,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-15176-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-15176-fees.bin",12920

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 15304 picked price 2048 12920 = true :=
  refinedCheck% geometry,15304,picked,price,2048,12920

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 12152 (0,0) (275599332319,320429727027) :=
  refinedFeeScan% suffixInput, "joint-refined-15176-fees.bin",12920

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 104054696324 := by
  decide +kernel

theorem word_checked : markWord 16 (height 15304) price = 424515938753 :=
  (word_of_scan (Y:=height 15304) (f:=price) (result:=(275599332319,320429727027))
    (small:=104054696324) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185170936 := by
  decide +kernel

theorem margin :
    grossWord 445185170936 15304 (height 15304) -
      (424515938753 + squareWords 15176 15304 16 (height 15304) Grid.Q) = 676443959 ∧
    424515938753 + squareWords 15176 15304 16 (height 15304) Grid.Q <
      grossWord 445185170936 15304 (height 15304) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 15176 15304 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^15176)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=15304) (picked:=picked) (price:=price)
    (roughWord:=445185170936) (marks:=424515938753) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row15176
