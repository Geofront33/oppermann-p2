import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedQuartets

namespace OppermannP2.HalfJoint.RefinedRows.Row21592

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 21592

def geometry : Geometry := ⟨1034,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-21592-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-21592-fees.bin",19248

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 21632 pickedAtScore priceAtScore 512 4812 = true :=
  refinedCheckFour% geometry,21632,pickedAtScore,priceAtScore,512,4812

theorem checked : check geometry 21632 picked price 2048 19248 = true :=
  full_of_four geometry (hi:=21632) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 18480 (0,0) (289485005573,321841045931) :=
  refinedFeeScan% suffixInput, "joint-refined-21592-fees.bin",19248

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109201745388 := by
  decide +kernel

theorem word_checked : markWord 16 (height 21632) price = 431075894578 :=
  (word_of_scan (Y:=height 21632) (f:=price) (result:=(289485005573,321841045931))
    (small:=109201745388) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323075 := by
  decide +kernel

theorem margin :
    grossWord 445185323075 21632 (height 21632) -
      (431075894578 + squareWords 21592 21632 16 (height 21632) Grid.Q) = 57392693 ∧
    431075894578 + squareWords 21592 21632 16 (height 21632) Grid.Q <
      grossWord 445185323075 21632 (height 21632) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 21592 21632 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^21592)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=21632) (picked:=picked) (price:=price)
    (roughWord:=445185323075) (marks:=431075894578) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row21592
namespace OppermannP2.HalfJoint.RefinedRows.Row21632

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 21632

def geometry : Geometry := ⟨1024,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-21632-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-21632-fees.bin",19288

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 21672 pickedAtScore priceAtScore 512 4822 = true :=
  refinedCheckFour% geometry,21672,pickedAtScore,priceAtScore,512,4822

theorem checked : check geometry 21672 picked price 2048 19288 = true :=
  full_of_four geometry (hi:=21672) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 18520 (0,0) (289549466283,321867129415) :=
  refinedFeeScan% suffixInput, "joint-refined-21632-fees.bin",19288

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109224718857 := by
  decide +kernel

theorem word_checked : markWord 16 (height 21672) price = 431124958903 :=
  (word_of_scan (Y:=height 21672) (f:=price) (result:=(289549466283,321867129415))
    (small:=109224718857) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323075 := by
  decide +kernel

theorem margin :
    grossWord 445185323075 21672 (height 21672) -
      (431124958903 + squareWords 21632 21672 16 (height 21672) Grid.Q) = 34672642 ∧
    431124958903 + squareWords 21632 21672 16 (height 21672) Grid.Q <
      grossWord 445185323075 21672 (height 21672) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 21632 21672 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^21632)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=21672) (picked:=picked) (price:=price)
    (roughWord:=445185323075) (marks:=431124958903) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row21632
namespace OppermannP2.HalfJoint.RefinedRows.Row21672

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 21672

def geometry : Geometry := ⟨1014,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-21672-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-21672-fees.bin",19328

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 21712 pickedAtScore priceAtScore 512 4832 = true :=
  refinedCheckFour% geometry,21712,pickedAtScore,priceAtScore,512,4832

theorem checked : check geometry 21712 picked price 2048 19328 = true :=
  full_of_four geometry (hi:=21712) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 18560 (0,0) (289613687288,321893716698) :=
  refinedFeeScan% suffixInput, "joint-refined-21672-fees.bin",19328

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109247606401 := by
  decide +kernel

theorem word_checked : markWord 16 (height 21712) price = 431174441073 :=
  (word_of_scan (Y:=height 21712) (f:=price) (result:=(289613687288,321893716698))
    (small:=109247606401) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323075 := by
  decide +kernel

theorem margin :
    grossWord 445185323075 21712 (height 21712) -
      (431174441073 + squareWords 21672 21712 16 (height 21712) Grid.Q) = 11436153 ∧
    431174441073 + squareWords 21672 21712 16 (height 21712) Grid.Q <
      grossWord 445185323075 21712 (height 21712) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 21672 21712 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^21672)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=21712) (picked:=picked) (price:=price)
    (roughWord:=445185323075) (marks:=431174441073) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row21672
namespace OppermannP2.HalfJoint.RefinedRows.Row21712

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 21712

def geometry : Geometry := ⟨1004,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-21712-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-21712-fees.bin",19364

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 21748 pickedAtScore priceAtScore 512 4841 = true :=
  refinedCheckFour% geometry,21748,pickedAtScore,priceAtScore,512,4841

theorem checked : check geometry 21748 picked price 2048 19364 = true :=
  full_of_four geometry (hi:=21748) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 18596 (0,0) (289671282013,321831592945) :=
  refinedFeeScan% suffixInput, "joint-refined-21712-fees.bin",19364

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109268132353 := by
  decide +kernel

theorem word_checked : markWord 16 (height 21748) price = 431132849858 :=
  (word_of_scan (Y:=height 21748) (f:=price) (result:=(289671282013,321831592945))
    (small:=109268132353) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323075 := by
  decide +kernel

theorem margin :
    grossWord 445185323075 21748 (height 21748) -
      (431132849858 + squareWords 21712 21748 16 (height 21748) Grid.Q) = 76564638 ∧
    431132849858 + squareWords 21712 21748 16 (height 21748) Grid.Q <
      grossWord 445185323075 21748 (height 21748) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 21712 21748 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^21712)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=21748) (picked:=picked) (price:=price)
    (roughWord:=445185323075) (marks:=431132849858) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row21712
