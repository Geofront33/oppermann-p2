import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedQuartets

namespace OppermannP2.HalfJoint.RefinedRows.Row22292

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 22292

def geometry : Geometry := ⟨859,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-22292-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-22292-fees.bin",19932

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 22316 pickedAtScore priceAtScore 512 4983 = true :=
  refinedCheckFour% geometry,22316,pickedAtScore,priceAtScore,512,4983

theorem checked : check geometry 22316 picked price 2048 19932 = true :=
  full_of_four geometry (hi:=22316) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 19164 (0,0) (290555161852,321949693472) :=
  refinedFeeScan% suffixInput, "joint-refined-22292-fees.bin",19932

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109583090116 := by
  decide +kernel

theorem word_checked : markWord 16 (height 22316) price = 431566009222 :=
  (word_of_scan (Y:=height 22316) (f:=price) (result:=(290555161852,321949693472))
    (small:=109583090116) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323076 := by
  decide +kernel

theorem margin :
    grossWord 445185323076 22316 (height 22316) -
      (431566009222 + squareWords 22292 22316 16 (height 22316) Grid.Q) = 4566153 ∧
    431566009222 + squareWords 22292 22316 16 (height 22316) Grid.Q <
      grossWord 445185323076 22316 (height 22316) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 22292 22316 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^22292)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=22316) (picked:=picked) (price:=price)
    (roughWord:=445185323076) (marks:=431566009222) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row22292
namespace OppermannP2.HalfJoint.RefinedRows.Row22316

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 22316

def geometry : Geometry := ⟨853,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-22316-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-22316-fees.bin",19952

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 22336 pickedAtScore priceAtScore 512 4988 = true :=
  refinedCheckFour% geometry,22336,pickedAtScore,priceAtScore,512,4988

theorem checked : check geometry 22336 picked price 2048 19952 = true :=
  full_of_four geometry (hi:=22336) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 19184 (0,0) (290585457376,321881485716) :=
  refinedFeeScan% suffixInput, "joint-refined-22316-fees.bin",19952

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109593884211 := by
  decide +kernel

theorem word_checked : markWord 16 (height 22336) price = 431508599025 :=
  (word_of_scan (Y:=height 22336) (f:=price) (result:=(290585457376,321881485716))
    (small:=109593884211) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323076 := by
  decide +kernel

theorem margin :
    grossWord 445185323076 22336 (height 22336) -
      (431508599025 + squareWords 22316 22336 16 (height 22336) Grid.Q) = 74353392 ∧
    431508599025 + squareWords 22316 22336 16 (height 22336) Grid.Q <
      grossWord 445185323076 22336 (height 22336) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 22316 22336 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^22316)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=22336) (picked:=picked) (price:=price)
    (roughWord:=445185323076) (marks:=431508599025) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row22316
namespace OppermannP2.HalfJoint.RefinedRows.Row22336

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 22336

def geometry : Geometry := ⟨848,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-22336-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-22336-fees.bin",19972

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 22356 pickedAtScore priceAtScore 512 4993 = true :=
  refinedCheckFour% geometry,22356,pickedAtScore,priceAtScore,512,4993

theorem checked : check geometry 22356 picked price 2048 19972 = true :=
  full_of_four geometry (hi:=22356) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 19204 (0,0) (290615696671,321894061071) :=
  refinedFeeScan% suffixInput, "joint-refined-22336-fees.bin",19972

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109604658384 := by
  decide +kernel

theorem word_checked : markWord 16 (height 22356) price = 431531952011 :=
  (word_of_scan (Y:=height 22356) (f:=price) (result:=(290615696671,321894061071))
    (small:=109604658384) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323076 := by
  decide +kernel

theorem margin :
    grossWord 445185323076 22356 (height 22356) -
      (431531952011 + squareWords 22336 22356 16 (height 22356) Grid.Q) = 63354967 ∧
    431531952011 + squareWords 22336 22356 16 (height 22356) Grid.Q <
      grossWord 445185323076 22356 (height 22356) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 22336 22356 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^22336)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=22356) (picked:=picked) (price:=price)
    (roughWord:=445185323076) (marks:=431531952011) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row22336
namespace OppermannP2.HalfJoint.RefinedRows.Row22356

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 22356

def geometry : Geometry := ⟨843,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-22356-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-22356-fees.bin",19992

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 22376 pickedAtScore priceAtScore 512 4998 = true :=
  refinedCheckFour% geometry,22376,pickedAtScore,priceAtScore,512,4998

theorem checked : check geometry 22376 picked price 2048 19992 = true :=
  full_of_four geometry (hi:=22376) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 19224 (0,0) (290645881262,321906753196) :=
  refinedFeeScan% suffixInput, "joint-refined-22356-fees.bin",19992

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109615413024 := by
  decide +kernel

theorem word_checked : markWord 16 (height 22376) price = 431555402228 :=
  (word_of_scan (Y:=height 22376) (f:=price) (result:=(290645881262,321906753196))
    (small:=109615413024) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323076 := by
  decide +kernel

theorem margin :
    grossWord 445185323076 22376 (height 22376) -
      (431555402228 + squareWords 22356 22376 16 (height 22376) Grid.Q) = 52236887 ∧
    431555402228 + squareWords 22356 22376 16 (height 22376) Grid.Q <
      grossWord 445185323076 22376 (height 22376) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 22356 22376 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^22356)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=22376) (picked:=picked) (price:=price)
    (roughWord:=445185323076) (marks:=431555402228) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row22356
