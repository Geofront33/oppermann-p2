import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedQuartets

namespace OppermannP2.HalfJoint.RefinedRows.Row22456

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 22456

def geometry : Geometry := ⟨818,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-22456-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-22456-fees.bin",20088

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 22472 pickedAtScore priceAtScore 512 5022 = true :=
  refinedCheckFour% geometry,22472,pickedAtScore,priceAtScore,512,5022

theorem checked : check geometry 22472 picked price 2048 20088 = true :=
  full_of_four geometry (hi:=22472) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 19320 (0,0) (290790012091,321889923503) :=
  refinedFeeScan% suffixInput, "joint-refined-22456-fees.bin",20088

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109666765180 := by
  decide +kernel

theorem word_checked : markWord 16 (height 22472) price = 431589941173 :=
  (word_of_scan (Y:=height 22472) (f:=price) (result:=(290790012091,321889923503))
    (small:=109666765180) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323076 := by
  decide +kernel

theorem margin :
    grossWord 445185323076 22472 (height 22472) -
      (431589941173 + squareWords 22456 22472 16 (height 22472) Grid.Q) = 76582008 ∧
    431589941173 + squareWords 22456 22472 16 (height 22472) Grid.Q <
      grossWord 445185323076 22472 (height 22472) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 22456 22472 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^22456)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=22472) (picked:=picked) (price:=price)
    (roughWord:=445185323076) (marks:=431589941173) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row22456
namespace OppermannP2.HalfJoint.RefinedRows.Row22472

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 22472

def geometry : Geometry := ⟨814,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-22472-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-22472-fees.bin",20104

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 22488 pickedAtScore priceAtScore 512 5026 = true :=
  refinedCheckFour% geometry,22488,pickedAtScore,priceAtScore,512,5026

theorem checked : check geometry 22488 picked price 2048 20104 = true :=
  full_of_four geometry (hi:=22488) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 19336 (0,0) (290813912555,321900492053) :=
  refinedFeeScan% suffixInput, "joint-refined-22472-fees.bin",20104

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109675280567 := by
  decide +kernel

theorem word_checked : markWord 16 (height 22488) price = 431609027843 :=
  (word_of_scan (Y:=height 22488) (f:=price) (result:=(290813912555,321900492053))
    (small:=109675280567) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323076 := by
  decide +kernel

theorem margin :
    grossWord 445185323076 22488 (height 22488) -
      (431609027843 + squareWords 22472 22488 16 (height 22488) Grid.Q) = 67259729 ∧
    431609027843 + squareWords 22472 22488 16 (height 22488) Grid.Q <
      grossWord 445185323076 22488 (height 22488) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 22472 22488 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^22472)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=22488) (picked:=picked) (price:=price)
    (roughWord:=445185323076) (marks:=431609027843) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row22472
namespace OppermannP2.HalfJoint.RefinedRows.Row22488

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 22488

def geometry : Geometry := ⟨810,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-22488-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-22488-fees.bin",20120

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 22504 pickedAtScore priceAtScore 512 5030 = true :=
  refinedCheckFour% geometry,22504,pickedAtScore,priceAtScore,512,5030

theorem checked : check geometry 22504 picked price 2048 20120 = true :=
  full_of_four geometry (hi:=22504) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 19352 (0,0) (290837778619,321910967309) :=
  refinedFeeScan% suffixInput, "joint-refined-22488-fees.bin",20120

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109683783668 := by
  decide +kernel

theorem word_checked : markWord 16 (height 22504) price = 431628008929 :=
  (word_of_scan (Y:=height 22504) (f:=price) (result:=(290837778619,321910967309))
    (small:=109683783668) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323076 := by
  decide +kernel

theorem margin :
    grossWord 445185323076 22504 (height 22504) -
      (431628008929 + squareWords 22488 22504 16 (height 22504) Grid.Q) = 58028940 ∧
    431628008929 + squareWords 22488 22504 16 (height 22504) Grid.Q <
      grossWord 445185323076 22504 (height 22504) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 22488 22504 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^22488)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=22504) (picked:=picked) (price:=price)
    (roughWord:=445185323076) (marks:=431628008929) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row22488
namespace OppermannP2.HalfJoint.RefinedRows.Row22504

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 22504

def geometry : Geometry := ⟨806,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-22504-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-22504-fees.bin",20136

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 22520 pickedAtScore priceAtScore 512 5034 = true :=
  refinedCheckFour% geometry,22520,pickedAtScore,priceAtScore,512,5034

theorem checked : check geometry 22520 picked price 2048 20136 = true :=
  full_of_four geometry (hi:=22520) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 19368 (0,0) (290861610352,321921349464) :=
  refinedFeeScan% suffixInput, "joint-refined-22504-fees.bin",20136

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109692274515 := by
  decide +kernel

theorem word_checked : markWord 16 (height 22520) price = 431646884656 :=
  (word_of_scan (Y:=height 22520) (f:=price) (result:=(290861610352,321921349464))
    (small:=109692274515) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323077 := by
  decide +kernel

theorem margin :
    grossWord 445185323077 22520 (height 22520) -
      (431646884656 + squareWords 22504 22520 16 (height 22520) Grid.Q) = 48889445 ∧
    431646884656 + squareWords 22504 22520 16 (height 22520) Grid.Q <
      grossWord 445185323077 22520 (height 22520) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 22504 22520 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^22504)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=22520) (picked:=picked) (price:=price)
    (roughWord:=445185323077) (marks:=431646884656) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row22504
