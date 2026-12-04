import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedQuartets

namespace OppermannP2.HalfJoint.RefinedRows.Row21420

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 21420

def geometry : Geometry := ⟨1077,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-21420-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-21420-fees.bin",19080

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 21464 pickedAtScore priceAtScore 512 4770 = true :=
  refinedCheckFour% geometry,21464,pickedAtScore,priceAtScore,512,4770

theorem checked : check geometry 21464 picked price 2048 19080 = true :=
  full_of_four geometry (hi:=21464) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 18312 (0,0) (289211625248,321819783767) :=
  refinedFeeScan% suffixInput, "joint-refined-21420-fees.bin",19080

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109104307686 := by
  decide +kernel

theorem word_checked : markWord 16 (height 21464) price = 430957163451 :=
  (word_of_scan (Y:=height 21464) (f:=price) (result:=(289211625248,321819783767))
    (small:=109104307686) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323075 := by
  decide +kernel

theorem margin :
    grossWord 445185323075 21464 (height 21464) -
      (430957163451 + squareWords 21420 21464 16 (height 21464) Grid.Q) = 64388586 ∧
    430957163451 + squareWords 21420 21464 16 (height 21464) Grid.Q <
      grossWord 445185323075 21464 (height 21464) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 21420 21464 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^21420)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=21464) (picked:=picked) (price:=price)
    (roughWord:=445185323075) (marks:=430957163451) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row21420
namespace OppermannP2.HalfJoint.RefinedRows.Row21464

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 21464

def geometry : Geometry := ⟨1066,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-21464-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-21464-fees.bin",19124

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 21508 pickedAtScore priceAtScore 512 4781 = true :=
  refinedCheckFour% geometry,21508,pickedAtScore,priceAtScore,512,4781

theorem checked : check geometry 21508 picked price 2048 19124 = true :=
  full_of_four geometry (hi:=21508) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 18356 (0,0) (289283641359,321849208529) :=
  refinedFeeScan% suffixInput, "joint-refined-21464-fees.bin",19124

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109129976363 := by
  decide +kernel

theorem word_checked : markWord 16 (height 21508) price = 431012265125 :=
  (word_of_scan (Y:=height 21508) (f:=price) (result:=(289283641359,321849208529))
    (small:=109129976363) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323075 := by
  decide +kernel

theorem margin :
    grossWord 445185323075 21508 (height 21508) -
      (431012265125 + squareWords 21464 21508 16 (height 21508) Grid.Q) = 38722296 ∧
    431012265125 + squareWords 21464 21508 16 (height 21508) Grid.Q <
      grossWord 445185323075 21508 (height 21508) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 21464 21508 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^21464)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=21508) (picked:=picked) (price:=price)
    (roughWord:=445185323075) (marks:=431012265125) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row21464
namespace OppermannP2.HalfJoint.RefinedRows.Row21508

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 21508

def geometry : Geometry := ⟨1055,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-21508-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-21508-fees.bin",19168

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 21552 pickedAtScore priceAtScore 512 4792 = true :=
  refinedCheckFour% geometry,21552,pickedAtScore,priceAtScore,512,4792

theorem checked : check geometry 21552 picked price 2048 19168 = true :=
  full_of_four geometry (hi:=21552) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 18400 (0,0) (289355360980,321877842392) :=
  refinedFeeScan% suffixInput, "joint-refined-21508-fees.bin",19168

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109155538653 := by
  decide +kernel

theorem word_checked : markWord 16 (height 21552) price = 431066469479 :=
  (word_of_scan (Y:=height 21552) (f:=price) (result:=(289355360980,321877842392))
    (small:=109155538653) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323075 := by
  decide +kernel

theorem margin :
    grossWord 445185323075 21552 (height 21552) -
      (431066469479 + squareWords 21508 21552 16 (height 21552) Grid.Q) = 13831231 ∧
    431066469479 + squareWords 21508 21552 16 (height 21552) Grid.Q <
      grossWord 445185323075 21552 (height 21552) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 21508 21552 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^21508)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=21552) (picked:=picked) (price:=price)
    (roughWord:=445185323075) (marks:=431066469479) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row21508
namespace OppermannP2.HalfJoint.RefinedRows.Row21552

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 21552

def geometry : Geometry := ⟨1044,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-21552-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-21552-fees.bin",19208

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 21592 pickedAtScore priceAtScore 512 4802 = true :=
  refinedCheckFour% geometry,21592,pickedAtScore,priceAtScore,512,4802

theorem checked : check geometry 21592 picked price 2048 19208 = true :=
  full_of_four geometry (hi:=21592) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 18440 (0,0) (289420303850,321815465475) :=
  refinedFeeScan% suffixInput, "joint-refined-21552-fees.bin",19208

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109178685550 := by
  decide +kernel

theorem word_checked : markWord 16 (height 21592) price = 431027246886 :=
  (word_of_scan (Y:=height 21592) (f:=price) (result:=(289420303850,321815465475))
    (small:=109178685550) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323075 := by
  decide +kernel

theorem margin :
    grossWord 445185323075 21592 (height 21592) -
      (431027246886 + squareWords 21552 21592 16 (height 21592) Grid.Q) = 79596961 ∧
    431027246886 + squareWords 21552 21592 16 (height 21592) Grid.Q <
      grossWord 445185323075 21592 (height 21592) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 21552 21592 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^21552)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=21592) (picked:=picked) (price:=price)
    (roughWord:=445185323075) (marks:=431027246886) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row21552
