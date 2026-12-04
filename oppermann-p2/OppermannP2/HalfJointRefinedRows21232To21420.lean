import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedQuartets

namespace OppermannP2.HalfJoint.RefinedRows.Row21232

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 21232

def geometry : Geometry := ⟨1124,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-21232-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-21232-fees.bin",18896

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 21280 pickedAtScore priceAtScore 512 4724 = true :=
  refinedCheckFour% geometry,21280,pickedAtScore,priceAtScore,512,4724

theorem checked : check geometry 21280 picked price 2048 18896 = true :=
  full_of_four geometry (hi:=21280) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 18128 (0,0) (288907217944,321789391163) :=
  refinedFeeScan% suffixInput, "joint-refined-21232-fees.bin",18896

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 108995798576 := by
  decide +kernel

theorem word_checked : markWord 16 (height 21280) price = 430818226927 :=
  (word_of_scan (Y:=height 21280) (f:=price) (result:=(288907217944,321789391163))
    (small:=108995798576) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323075 := by
  decide +kernel

theorem margin :
    grossWord 445185323075 21280 (height 21280) -
      (430818226927 + squareWords 21232 21280 16 (height 21280) Grid.Q) = 78891675 ∧
    430818226927 + squareWords 21232 21280 16 (height 21280) Grid.Q <
      grossWord 445185323075 21280 (height 21280) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 21232 21280 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^21232)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=21280) (picked:=picked) (price:=price)
    (roughWord:=445185323075) (marks:=430818226927) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row21232
namespace OppermannP2.HalfJoint.RefinedRows.Row21280

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 21280

def geometry : Geometry := ⟨1112,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-21280-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-21280-fees.bin",18944

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 21328 pickedAtScore priceAtScore 512 4736 = true :=
  refinedCheckFour% geometry,21328,pickedAtScore,priceAtScore,512,4736

theorem checked : check geometry 21328 picked price 2048 18944 = true :=
  full_of_four geometry (hi:=21328) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 18176 (0,0) (288987139019,321820394914) :=
  refinedFeeScan% suffixInput, "joint-refined-21280-fees.bin",18944

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109024288429 := by
  decide +kernel

theorem word_checked : markWord 16 (height 21328) price = 430877729670 :=
  (word_of_scan (Y:=height 21328) (f:=price) (result:=(288987139019,321820394914))
    (small:=109024288429) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323075 := by
  decide +kernel

theorem margin :
    grossWord 445185323075 21328 (height 21328) -
      (430877729670 + squareWords 21280 21328 16 (height 21328) Grid.Q) = 52060132 ∧
    430877729670 + squareWords 21280 21328 16 (height 21328) Grid.Q <
      grossWord 445185323075 21328 (height 21328) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 21280 21328 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^21280)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=21328) (picked:=picked) (price:=price)
    (roughWord:=445185323075) (marks:=430877729670) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row21280
namespace OppermannP2.HalfJoint.RefinedRows.Row21328

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 21328

def geometry : Geometry := ⟨1100,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-21328-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-21328-fees.bin",18992

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 21376 pickedAtScore priceAtScore 512 4748 = true :=
  refinedCheckFour% geometry,21376,pickedAtScore,priceAtScore,512,4748

theorem checked : check geometry 21376 picked price 2048 18992 = true :=
  full_of_four geometry (hi:=21376) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 18224 (0,0) (289066698638,321850907650) :=
  refinedFeeScan% suffixInput, "joint-refined-21328-fees.bin",18992

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109052648463 := by
  decide +kernel

theorem word_checked : markWord 16 (height 21376) price = 430936611538 :=
  (word_of_scan (Y:=height 21376) (f:=price) (result:=(289066698638,321850907650))
    (small:=109052648463) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323075 := by
  decide +kernel

theorem margin :
    grossWord 445185323075 21376 (height 21376) -
      (430936611538 + squareWords 21328 21376 16 (height 21376) Grid.Q) = 25700393 ∧
    430936611538 + squareWords 21328 21376 16 (height 21376) Grid.Q <
      grossWord 445185323075 21376 (height 21376) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 21328 21376 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^21328)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=21376) (picked:=picked) (price:=price)
    (roughWord:=445185323075) (marks:=430936611538) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row21328
namespace OppermannP2.HalfJoint.RefinedRows.Row21376

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 21376

def geometry : Geometry := ⟨1088,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-21376-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-21376-fees.bin",19036

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 21420 pickedAtScore priceAtScore 512 4759 = true :=
  refinedCheckFour% geometry,21420,pickedAtScore,priceAtScore,512,4759

theorem checked : check geometry 21420 picked price 2048 19036 = true :=
  full_of_four geometry (hi:=21420) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 18268 (0,0) (289139310892,321790208290) :=
  refinedFeeScan% suffixInput, "joint-refined-21376-fees.bin",19036

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109078531992 := by
  decide +kernel

theorem word_checked : markWord 16 (height 21420) price = 430901804010 :=
  (word_of_scan (Y:=height 21420) (f:=price) (result:=(289139310892,321790208290))
    (small:=109078531992) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323075 := by
  decide +kernel

theorem margin :
    grossWord 445185323075 21420 (height 21420) -
      (430901804010 + squareWords 21376 21420 16 (height 21420) Grid.Q) = 90189788 ∧
    430901804010 + squareWords 21376 21420 16 (height 21420) Grid.Q <
      grossWord 445185323075 21420 (height 21420) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 21376 21420 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^21376)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=21420) (picked:=picked) (price:=price)
    (roughWord:=445185323075) (marks:=430901804010) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row21376
