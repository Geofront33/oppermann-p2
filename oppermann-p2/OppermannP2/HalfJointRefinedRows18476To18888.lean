import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedFamilyReplay

namespace OppermannP2.HalfJoint.RefinedRows.Row18476

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18476

def geometry : Geometry := ⟨1813,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-18476-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-18476-fees.bin",16196

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 18580 picked price 2048 16196 = true :=
  refinedCheck% geometry,18580,picked,price,2048,16196

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 15428 (0,0) (283754634376,321487919265) :=
  refinedFeeScan% suffixInput, "joint-refined-18476-fees.bin",16196

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 107142960644 := by
  decide +kernel

theorem word_checked : markWord 16 (height 18580) price = 428663327888 :=
  (word_of_scan (Y:=height 18580) (f:=price) (result:=(283754634376,321487919265))
    (small:=107142960644) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185322495 := by
  decide +kernel

theorem margin :
    grossWord 445185322495 18580 (height 18580) -
      (428663327888 + squareWords 18476 18580 16 (height 18580) Grid.Q) = 119223609 ∧
    428663327888 + squareWords 18476 18580 16 (height 18580) Grid.Q <
      grossWord 445185322495 18580 (height 18580) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 18476 18580 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^18476)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=18580) (picked:=picked) (price:=price)
    (roughWord:=445185322495) (marks:=428663327888) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row18476
namespace OppermannP2.HalfJoint.RefinedRows.Row18580

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18580

def geometry : Geometry := ⟨1787,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-18580-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-18580-fees.bin",16300

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 18684 picked price 2048 16300 = true :=
  refinedCheck% geometry,18684,picked,price,2048,16300

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 15532 (0,0) (283979607883,321555876990) :=
  refinedFeeScan% suffixInput, "joint-refined-18580-fees.bin",16300

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 107223954017 := by
  decide +kernel

theorem word_checked : markWord 16 (height 18684) price = 428812304712 :=
  (word_of_scan (Y:=height 18684) (f:=price) (result:=(283979607883,321555876990))
    (small:=107223954017) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185322594 := by
  decide +kernel

theorem margin :
    grossWord 445185322594 18684 (height 18684) -
      (428812304712 + squareWords 18580 18684 16 (height 18684) Grid.Q) = 63220947 ∧
    428812304712 + squareWords 18580 18684 16 (height 18684) Grid.Q <
      grossWord 445185322594 18684 (height 18684) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 18580 18684 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^18580)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=18684) (picked:=picked) (price:=price)
    (roughWord:=445185322594) (marks:=428812304712) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row18580
namespace OppermannP2.HalfJoint.RefinedRows.Row18684

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18684

def geometry : Geometry := ⟨1761,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-18684-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-18684-fees.bin",16404

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 18788 picked price 2048 16404 = true :=
  refinedCheck% geometry,18788,picked,price,2048,16404

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 15636 (0,0) (284202279499,321625436975) :=
  refinedFeeScan% suffixInput, "joint-refined-18684-fees.bin",16404

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 107304048653 := by
  decide +kernel

theorem word_checked : markWord 16 (height 18788) price = 428961984796 :=
  (word_of_scan (Y:=height 18788) (f:=price) (result:=(284202279499,321625436975))
    (small:=107304048653) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185322667 := by
  decide +kernel

theorem margin :
    grossWord 445185322667 18788 (height 18788) -
      (428961984796 + squareWords 18684 18788 16 (height 18788) Grid.Q) = 5466951 ∧
    428961984796 + squareWords 18684 18788 16 (height 18788) Grid.Q <
      grossWord 445185322667 18788 (height 18788) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 18684 18788 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^18684)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=18788) (picked:=picked) (price:=price)
    (roughWord:=445185322667) (marks:=428961984796) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row18684
namespace OppermannP2.HalfJoint.RefinedRows.Row18788

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18788

def geometry : Geometry := ⟨1735,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-18788-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-18788-fees.bin",16504

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 18888 picked price 2048 16504 = true :=
  refinedCheck% geometry,18888,picked,price,2048,16504

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 15736 (0,0) (284414153579,321553960955) :=
  refinedFeeScan% suffixInput, "joint-refined-18788-fees.bin",16504

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 107380223877 := by
  decide +kernel

theorem word_checked : markWord 16 (height 18888) price = 428966708228 :=
  (word_of_scan (Y:=height 18888) (f:=price) (result:=(284414153579,321553960955))
    (small:=107380223877) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185322738 := by
  decide +kernel

theorem margin :
    grossWord 445185322738 18888 (height 18888) -
      (428966708228 + squareWords 18788 18888 16 (height 18888) Grid.Q) = 88162038 ∧
    428966708228 + squareWords 18788 18888 16 (height 18888) Grid.Q <
      grossWord 445185322738 18888 (height 18888) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 18788 18888 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^18788)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=18888) (picked:=picked) (price:=price)
    (roughWord:=445185322738) (marks:=428966708228) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row18788
