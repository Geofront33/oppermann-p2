import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedQuartets

namespace OppermannP2.HalfJoint.RefinedRows.Row21020

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 21020

def geometry : Geometry := ⟨1177,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-21020-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-21020-fees.bin",18692

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 21076 pickedAtScore priceAtScore 512 4673 = true :=
  refinedCheckFour% geometry,21076,pickedAtScore,priceAtScore,512,4673

theorem checked : check geometry 21076 picked price 2048 18692 = true :=
  full_of_four geometry (hi:=21076) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 17924 (0,0) (288563475131,321838459970) :=
  refinedFeeScan% suffixInput, "joint-refined-21020-fees.bin",18692

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 108873247317 := by
  decide +kernel

theorem word_checked : markWord 16 (height 21076) price = 430744705167 :=
  (word_of_scan (Y:=height 21076) (f:=price) (result:=(288563475131,321838459970))
    (small:=108873247317) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323073 := by
  decide +kernel

theorem margin :
    grossWord 445185323073 21076 (height 21076) -
      (430744705167 + squareWords 21020 21076 16 (height 21076) Grid.Q) = 11873718 ∧
    430744705167 + squareWords 21020 21076 16 (height 21076) Grid.Q <
      grossWord 445185323073 21076 (height 21076) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 21020 21076 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^21020)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=21076) (picked:=picked) (price:=price)
    (roughWord:=445185323073) (marks:=430744705167) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row21020
namespace OppermannP2.HalfJoint.RefinedRows.Row21076

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 21076

def geometry : Geometry := ⟨1163,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-21076-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-21076-fees.bin",18744

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 21128 pickedAtScore priceAtScore 512 4686 = true :=
  refinedCheckFour% geometry,21128,pickedAtScore,priceAtScore,512,4686

theorem checked : check geometry 21128 picked price 2048 18744 = true :=
  full_of_four geometry (hi:=21128) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 17976 (0,0) (288651727283,321779082345) :=
  refinedFeeScan% suffixInput, "joint-refined-21076-fees.bin",18744

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 108904713925 := by
  decide +kernel

theorem word_checked : markWord 16 (height 21128) price = 430716804242 :=
  (word_of_scan (Y:=height 21128) (f:=price) (result:=(288651727283,321779082345))
    (small:=108904713925) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323074 := by
  decide +kernel

theorem margin :
    grossWord 445185323074 21128 (height 21128) -
      (430716804242 + squareWords 21076 21128 16 (height 21128) Grid.Q) = 75860383 ∧
    430716804242 + squareWords 21076 21128 16 (height 21128) Grid.Q <
      grossWord 445185323074 21128 (height 21128) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 21076 21128 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^21076)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=21128) (picked:=picked) (price:=price)
    (roughWord:=445185323074) (marks:=430716804242) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row21076
namespace OppermannP2.HalfJoint.RefinedRows.Row21128

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 21128

def geometry : Geometry := ⟨1150,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-21128-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-21128-fees.bin",18796

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 21180 pickedAtScore priceAtScore 512 4699 = true :=
  refinedCheckFour% geometry,21180,pickedAtScore,priceAtScore,512,4699

theorem checked : check geometry 21180 picked price 2048 18796 = true :=
  full_of_four geometry (hi:=21180) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 18028 (0,0) (288739548053,321813300184) :=
  refinedFeeScan% suffixInput, "joint-refined-21128-fees.bin",18796

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 108936023735 := by
  decide +kernel

theorem word_checked : markWord 16 (height 21180) price = 430782341934 :=
  (word_of_scan (Y:=height 21180) (f:=price) (result:=(288739548053,321813300184))
    (small:=108936023735) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323074 := by
  decide +kernel

theorem margin :
    grossWord 445185323074 21180 (height 21180) -
      (430782341934 + squareWords 21128 21180 16 (height 21180) Grid.Q) = 46228383 ∧
    430782341934 + squareWords 21128 21180 16 (height 21180) Grid.Q <
      grossWord 445185323074 21180 (height 21180) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 21128 21180 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^21128)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=21180) (picked:=picked) (price:=price)
    (roughWord:=445185323074) (marks:=430782341934) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row21128
namespace OppermannP2.HalfJoint.RefinedRows.Row21180

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 21180

def geometry : Geometry := ⟨1137,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-21180-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-21180-fees.bin",18848

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 21232 pickedAtScore priceAtScore 512 4712 = true :=
  refinedCheckFour% geometry,21232,pickedAtScore,priceAtScore,512,4712

theorem checked : check geometry 21232 picked price 2048 18848 = true :=
  full_of_four geometry (hi:=21232) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 18080 (0,0) (288826936163,321848296013) :=
  refinedFeeScan% suffixInput, "joint-refined-21180-fees.bin",18848

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 108967177896 := by
  decide +kernel

theorem word_checked : markWord 16 (height 21232) price = 430848501917 :=
  (word_of_scan (Y:=height 21232) (f:=price) (result:=(288826936163,321848296013))
    (small:=108967177896) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323074 := by
  decide +kernel

theorem margin :
    grossWord 445185323074 21232 (height 21232) -
      (430848501917 + squareWords 21180 21232 16 (height 21232) Grid.Q) = 15795387 ∧
    430848501917 + squareWords 21180 21232 16 (height 21232) Grid.Q <
      grossWord 445185323074 21232 (height 21232) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 21180 21232 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^21180)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=21232) (picked:=picked) (price:=price)
    (roughWord:=445185323074) (marks:=430848501917) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row21180
