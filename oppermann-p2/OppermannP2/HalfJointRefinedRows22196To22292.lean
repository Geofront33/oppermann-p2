import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedQuartets

namespace OppermannP2.HalfJoint.RefinedRows.Row22196

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 22196

def geometry : Geometry := ⟨883,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-22196-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-22196-fees.bin",19836

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 22220 pickedAtScore priceAtScore 512 4959 = true :=
  refinedCheckFour% geometry,22220,pickedAtScore,priceAtScore,512,4959

theorem checked : check geometry 22220 picked price 2048 19836 = true :=
  full_of_four geometry (hi:=22220) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 19068 (0,0) (290408982076,321887458557) :=
  refinedFeeScan% suffixInput, "joint-refined-22196-fees.bin",19836

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109531005459 := by
  decide +kernel

theorem word_checked : markWord 16 (height 22220) price = 431451672934 :=
  (word_of_scan (Y:=height 22220) (f:=price) (result:=(290408982076,321887458557))
    (small:=109531005459) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323076 := by
  decide +kernel

theorem margin :
    grossWord 445185323076 22220 (height 22220) -
      (431451672934 + squareWords 22196 22220 16 (height 22220) Grid.Q) = 59177720 ∧
    431451672934 + squareWords 22196 22220 16 (height 22220) Grid.Q <
      grossWord 445185323076 22220 (height 22220) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 22196 22220 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^22196)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=22220) (picked:=picked) (price:=price)
    (roughWord:=445185323076) (marks:=431451672934) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row22196
namespace OppermannP2.HalfJoint.RefinedRows.Row22220

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 22220

def geometry : Geometry := ⟨877,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-22220-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-22220-fees.bin",19860

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 22244 pickedAtScore priceAtScore 512 4965 = true :=
  refinedCheckFour% geometry,22244,pickedAtScore,priceAtScore,512,4965

theorem checked : check geometry 22244 picked price 2048 19860 = true :=
  full_of_four geometry (hi:=22244) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 19092 (0,0) (290445646693,321903342629) :=
  refinedFeeScan% suffixInput, "joint-refined-22220-fees.bin",19860

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109544069407 := by
  decide +kernel

theorem word_checked : markWord 16 (height 22244) price = 431480625147 :=
  (word_of_scan (Y:=height 22244) (f:=price) (result:=(290445646693,321903342629))
    (small:=109544069407) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323076 := by
  decide +kernel

theorem margin :
    grossWord 445185323076 22244 (height 22244) -
      (431480625147 + squareWords 22220 22244 16 (height 22244) Grid.Q) = 45205758 ∧
    431480625147 + squareWords 22220 22244 16 (height 22244) Grid.Q <
      grossWord 445185323076 22244 (height 22244) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 22220 22244 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^22220)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=22244) (picked:=picked) (price:=price)
    (roughWord:=445185323076) (marks:=431480625147) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row22220
namespace OppermannP2.HalfJoint.RefinedRows.Row22244

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 22244

def geometry : Geometry := ⟨871,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-22244-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-22244-fees.bin",19884

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 22268 pickedAtScore priceAtScore 512 4971 = true :=
  refinedCheckFour% geometry,22268,pickedAtScore,priceAtScore,512,4971

theorem checked : check geometry 22268 picked price 2048 19884 = true :=
  full_of_four geometry (hi:=22268) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 19116 (0,0) (290482231357,321919011435) :=
  refinedFeeScan% suffixInput, "joint-refined-22244-fees.bin",19884

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109557104773 := by
  decide +kernel

theorem word_checked : markWord 16 (height 22268) price = 431509333502 :=
  (word_of_scan (Y:=height 22268) (f:=price) (result:=(290482231357,321919011435))
    (small:=109557104773) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323076 := by
  decide +kernel

theorem margin :
    grossWord 445185323076 22268 (height 22268) -
      (431509333502 + squareWords 22244 22268 16 (height 22268) Grid.Q) = 31444868 ∧
    431509333502 + squareWords 22244 22268 16 (height 22268) Grid.Q <
      grossWord 445185323076 22268 (height 22268) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 22244 22268 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^22244)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=22268) (picked:=picked) (price:=price)
    (roughWord:=445185323076) (marks:=431509333502) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row22244
namespace OppermannP2.HalfJoint.RefinedRows.Row22268

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 22268

def geometry : Geometry := ⟨865,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-22268-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-22268-fees.bin",19908

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 22292 pickedAtScore priceAtScore 512 4977 = true :=
  refinedCheckFour% geometry,22292,pickedAtScore,priceAtScore,512,4977

theorem checked : check geometry 22292 picked price 2048 19908 = true :=
  full_of_four geometry (hi:=22292) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 19140 (0,0) (290518736325,321934460604) :=
  refinedFeeScan% suffixInput, "joint-refined-22268-fees.bin",19908

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109570111646 := by
  decide +kernel

theorem word_checked : markWord 16 (height 22292) price = 431537793719 :=
  (word_of_scan (Y:=height 22292) (f:=price) (result:=(290518736325,321934460604))
    (small:=109570111646) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323076 := by
  decide +kernel

theorem margin :
    grossWord 445185323076 22292 (height 22292) -
      (431537793719 + squareWords 22268 22292 16 (height 22292) Grid.Q) = 17899439 ∧
    431537793719 + squareWords 22268 22292 16 (height 22292) Grid.Q <
      grossWord 445185323076 22292 (height 22292) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 22268 22292 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^22268)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=22292) (picked:=picked) (price:=price)
    (roughWord:=445185323076) (marks:=431537793719) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row22268
