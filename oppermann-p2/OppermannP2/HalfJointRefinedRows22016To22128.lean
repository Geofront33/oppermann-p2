import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedQuartets

namespace OppermannP2.HalfJoint.RefinedRows.Row22016

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 22016

def geometry : Geometry := ⟨928,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-22016-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-22016-fees.bin",19660

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 22044 pickedAtScore priceAtScore 512 4915 = true :=
  refinedCheckFour% geometry,22044,pickedAtScore,priceAtScore,512,4915

theorem checked : check geometry 22044 picked price 2048 19660 = true :=
  full_of_four geometry (hi:=22044) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 18892 (0,0) (290137640056,321855861089) :=
  refinedFeeScan% suffixInput, "joint-refined-22016-fees.bin",19660

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109434320743 := by
  decide +kernel

theorem word_checked : markWord 16 (height 22044) price = 431323359722 :=
  (word_of_scan (Y:=height 22044) (f:=price) (result:=(290137640056,321855861089))
    (small:=109434320743) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323076 := by
  decide +kernel

theorem margin :
    grossWord 445185323076 22044 (height 22044) -
      (431323359722 + squareWords 22016 22044 16 (height 22044) Grid.Q) = 76623641 ∧
    431323359722 + squareWords 22016 22044 16 (height 22044) Grid.Q <
      grossWord 445185323076 22044 (height 22044) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 22016 22044 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^22016)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=22044) (picked:=picked) (price:=price)
    (roughWord:=445185323076) (marks:=431323359722) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row22016
namespace OppermannP2.HalfJoint.RefinedRows.Row22044

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 22044

def geometry : Geometry := ⟨921,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-22044-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-22044-fees.bin",19688

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 22072 pickedAtScore priceAtScore 512 4922 = true :=
  refinedCheckFour% geometry,22072,pickedAtScore,priceAtScore,512,4922

theorem checked : check geometry 22072 picked price 2048 19688 = true :=
  full_of_four geometry (hi:=22072) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 18920 (0,0) (290181100620,321873754635) :=
  refinedFeeScan% suffixInput, "joint-refined-22044-fees.bin",19688

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109449807042 := by
  decide +kernel

theorem word_checked : markWord 16 (height 22072) price = 431356744536 :=
  (word_of_scan (Y:=height 22072) (f:=price) (result:=(290181100620,321873754635))
    (small:=109449807042) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323076 := by
  decide +kernel

theorem margin :
    grossWord 445185323076 22072 (height 22072) -
      (431356744536 + squareWords 22044 22072 16 (height 22072) Grid.Q) = 60996902 ∧
    431356744536 + squareWords 22044 22072 16 (height 22072) Grid.Q <
      grossWord 445185323076 22072 (height 22072) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 22044 22072 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^22044)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=22072) (picked:=picked) (price:=price)
    (roughWord:=445185323076) (marks:=431356744536) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row22044
namespace OppermannP2.HalfJoint.RefinedRows.Row22072

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 22072

def geometry : Geometry := ⟨914,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-22072-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-22072-fees.bin",19716

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 22100 pickedAtScore priceAtScore 512 4929 = true :=
  refinedCheckFour% geometry,22100,pickedAtScore,priceAtScore,512,4929

theorem checked : check geometry 22100 picked price 2048 19716 = true :=
  full_of_four geometry (hi:=22100) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 18948 (0,0) (290224449847,321891380054) :=
  refinedFeeScan% suffixInput, "joint-refined-22072-fees.bin",19716

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109465253518 := by
  decide +kernel

theorem word_checked : markWord 16 (height 22100) price = 431389821388 :=
  (word_of_scan (Y:=height 22100) (f:=price) (result:=(290224449847,321891380054))
    (small:=109465253518) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323076 := by
  decide +kernel

theorem margin :
    grossWord 445185323076 22100 (height 22100) -
      (431389821388 + squareWords 22072 22100 16 (height 22100) Grid.Q) = 45632432 ∧
    431389821388 + squareWords 22072 22100 16 (height 22100) Grid.Q <
      grossWord 445185323076 22100 (height 22100) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 22072 22100 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^22072)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=22100) (picked:=picked) (price:=price)
    (roughWord:=445185323076) (marks:=431389821388) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row22072
namespace OppermannP2.HalfJoint.RefinedRows.Row22100

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 22100

def geometry : Geometry := ⟨907,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-22100-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-22100-fees.bin",19744

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 22128 pickedAtScore priceAtScore 512 4936 = true :=
  refinedCheckFour% geometry,22128,pickedAtScore,priceAtScore,512,4936

theorem checked : check geometry 22128 picked price 2048 19744 = true :=
  full_of_four geometry (hi:=22128) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 18976 (0,0) (290267688142,321909128776) :=
  refinedFeeScan% suffixInput, "joint-refined-22100-fees.bin",19744

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109480660296 := by
  decide +kernel

theorem word_checked : markWord 16 (height 22128) price = 431422981833 :=
  (word_of_scan (Y:=height 22128) (f:=price) (result:=(290267688142,321909128776))
    (small:=109480660296) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323076 := by
  decide +kernel

theorem margin :
    grossWord 445185323076 22128 (height 22128) -
      (431422981833 + squareWords 22100 22128 16 (height 22128) Grid.Q) = 30138853 ∧
    431422981833 + squareWords 22100 22128 16 (height 22128) Grid.Q <
      grossWord 445185323076 22128 (height 22128) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 22100 22128 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^22100)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=22128) (picked:=picked) (price:=price)
    (roughWord:=445185323076) (marks:=431422981833) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row22100
