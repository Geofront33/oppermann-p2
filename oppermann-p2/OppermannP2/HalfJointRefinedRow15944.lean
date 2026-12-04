import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedFamilyReplay

namespace OppermannP2.HalfJoint.RefinedRows.Row15944

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 15944

def geometry : Geometry := ⟨2446,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-15944-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-15944-fees.bin",13688

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 16072 picked price 2048 13688 = true :=
  refinedCheck% geometry,16072,picked,price,2048,13688

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 12920 (0,0) (277648330676,320907186239) :=
  refinedFeeScan% suffixInput, "joint-refined-15944-fees.bin",13688

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 104880896026 := by
  decide +kernel

theorem word_checked : markWord 16 (height 16072) price = 425819831974 :=
  (word_of_scan (Y:=height 16072) (f:=price) (result:=(277648330676,320907186239))
    (small:=104880896026) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185279767 := by
  decide +kernel

theorem margin :
    grossWord 445185279767 16072 (height 16072) -
      (425819831974 + squareWords 15944 16072 16 (height 16072) Grid.Q) = 348408783 ∧
    425819831974 + squareWords 15944 16072 16 (height 16072) Grid.Q <
      grossWord 445185279767 16072 (height 16072) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 15944 16072 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^15944)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=16072) (picked:=picked) (price:=price)
    (roughWord:=445185279767) (marks:=425819831974) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row15944
