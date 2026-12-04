import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedQuartets

namespace OppermannP2.HalfJoint.RefinedRows.Row20788

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20788

def geometry : Geometry := ⟨1235,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-20788-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-20788-fees.bin",18464

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 20848 pickedAtScore priceAtScore 512 4616 = true :=
  refinedCheckFour% geometry,20848,pickedAtScore,priceAtScore,512,4616

theorem checked : check geometry 20848 picked price 2048 18464 = true :=
  full_of_four geometry (hi:=20848) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 17696 (0,0) (288171293763,321782168842) :=
  refinedFeeScan% suffixInput, "joint-refined-20788-fees.bin",18464

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 108733398377 := by
  decide +kernel

theorem word_checked : markWord 16 (height 20848) price = 430548520252 :=
  (word_of_scan (Y:=height 20848) (f:=price) (result:=(288171293763,321782168842))
    (small:=108733398377) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323069 := by
  decide +kernel

theorem margin :
    grossWord 445185323069 20848 (height 20848) -
      (430548520252 + squareWords 20788 20848 16 (height 20848) Grid.Q) = 47676722 ∧
    430548520252 + squareWords 20788 20848 16 (height 20848) Grid.Q <
      grossWord 445185323069 20848 (height 20848) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 20788 20848 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^20788)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=20848) (picked:=picked) (price:=price)
    (roughWord:=445185323069) (marks:=430548520252) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row20788
namespace OppermannP2.HalfJoint.RefinedRows.Row20848

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20848

def geometry : Geometry := ⟨1220,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-20848-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-20848-fees.bin",18524

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 20908 pickedAtScore priceAtScore 512 4631 = true :=
  refinedCheckFour% geometry,20908,pickedAtScore,priceAtScore,512,4631

theorem checked : check geometry 20908 picked price 2048 18524 = true :=
  full_of_four geometry (hi:=20908) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 17756 (0,0) (288275332600,321820962169) :=
  refinedFeeScan% suffixInput, "joint-refined-20848-fees.bin",18524

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 108770500749 := by
  decide +kernel

theorem word_checked : markWord 16 (height 20908) price = 430624427849 :=
  (word_of_scan (Y:=height 20908) (f:=price) (result:=(288275332600,321820962169))
    (small:=108770500749) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323070 := by
  decide +kernel

theorem margin :
    grossWord 445185323070 20908 (height 20908) -
      (430624427849 + squareWords 20848 20908 16 (height 20908) Grid.Q) = 14319561 ∧
    430624427849 + squareWords 20848 20908 16 (height 20908) Grid.Q <
      grossWord 445185323070 20908 (height 20908) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 20848 20908 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^20848)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=20908) (picked:=picked) (price:=price)
    (roughWord:=445185323070) (marks:=430624427849) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row20848
namespace OppermannP2.HalfJoint.RefinedRows.Row20908

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20908

def geometry : Geometry := ⟨1205,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-20908-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-20908-fees.bin",18580

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 20964 pickedAtScore priceAtScore 512 4645 = true :=
  refinedCheckFour% geometry,20964,pickedAtScore,priceAtScore,512,4645

theorem checked : check geometry 20964 picked price 2048 18580 = true :=
  full_of_four geometry (hi:=20964) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 17812 (0,0) (288371891323,321764616916) :=
  refinedFeeScan% suffixInput, "joint-refined-20908-fees.bin",18580

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 108804935223 := by
  decide +kernel

theorem word_checked : markWord 16 (height 20964) price = 430602528111 :=
  (word_of_scan (Y:=height 20964) (f:=price) (result:=(288371891323,321764616916))
    (small:=108804935223) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323071 := by
  decide +kernel

theorem margin :
    grossWord 445185323071 20964 (height 20964) -
      (430602528111 + squareWords 20908 20964 16 (height 20964) Grid.Q) = 75709713 ∧
    430602528111 + squareWords 20908 20964 16 (height 20964) Grid.Q <
      grossWord 445185323071 20964 (height 20964) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 20908 20964 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^20908)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=20964) (picked:=picked) (price:=price)
    (roughWord:=445185323071) (marks:=430602528111) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row20908
namespace OppermannP2.HalfJoint.RefinedRows.Row20964

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20964

def geometry : Geometry := ⟨1191,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-20964-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-20964-fees.bin",18636

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 21020 pickedAtScore priceAtScore 512 4659 = true :=
  refinedCheckFour% geometry,21020,pickedAtScore,priceAtScore,512,4659

theorem checked : check geometry 21020 picked price 2048 18636 = true :=
  full_of_four geometry (hi:=21020) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 17868 (0,0) (288467939509,321802214533) :=
  refinedFeeScan% suffixInput, "joint-refined-20964-fees.bin",18636

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 108839183601 := by
  decide +kernel

theorem word_checked : markWord 16 (height 21020) price = 430674385090 :=
  (word_of_scan (Y:=height 21020) (f:=price) (result:=(288467939509,321802214533))
    (small:=108839183601) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323071 := by
  decide +kernel

theorem margin :
    grossWord 445185323071 21020 (height 21020) -
      (430674385090 + squareWords 20964 21020 16 (height 21020) Grid.Q) = 43129314 ∧
    430674385090 + squareWords 20964 21020 16 (height 21020) Grid.Q <
      grossWord 445185323071 21020 (height 21020) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 20964 21020 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^20964)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=21020) (picked:=picked) (price:=price)
    (roughWord:=445185323071) (marks:=430674385090) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row20964
