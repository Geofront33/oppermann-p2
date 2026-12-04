import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedQuartets

namespace OppermannP2.HalfJoint.RefinedRows.Row19952

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 19952

def geometry : Geometry := ⟨1444,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-19952-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-19952-fees.bin",17648

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 20032 pickedAtScore priceAtScore 512 4412 = true :=
  refinedCheckFour% geometry,20032,pickedAtScore,priceAtScore,512,4412

theorem checked : check geometry 20032 picked price 2048 17648 = true :=
  full_of_four geometry (hi:=20032) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 16880 (0,0) (286694688599,321741228897) :=
  refinedFeeScan% suffixInput, "joint-refined-19952-fees.bin",17648

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 108206425919 := by
  decide +kernel

theorem word_checked : markWord 16 (height 20032) price = 429980438996 :=
  (word_of_scan (Y:=height 20032) (f:=price) (result:=(286694688599,321741228897))
    (small:=108206425919) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323039 := by
  decide +kernel

theorem margin :
    grossWord 445185323039 20032 (height 20032) -
      (429980438996 + squareWords 19952 20032 16 (height 20032) Grid.Q) = 11334365 ∧
    429980438996 + squareWords 19952 20032 16 (height 20032) Grid.Q <
      grossWord 445185323039 20032 (height 20032) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 19952 20032 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^19952)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=20032) (picked:=picked) (price:=price)
    (roughWord:=445185323039) (marks:=429980438996) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row19952
namespace OppermannP2.HalfJoint.RefinedRows.Row20032

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20032

def geometry : Geometry := ⟨1424,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-20032-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-20032-fees.bin",17724

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 20108 pickedAtScore priceAtScore 512 4431 = true :=
  refinedCheckFour% geometry,20108,pickedAtScore,priceAtScore,512,4431

theorem checked : check geometry 20108 picked price 2048 17724 = true :=
  full_of_four geometry (hi:=20108) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 16956 (0,0) (286837227446,321686354415) :=
  refinedFeeScan% suffixInput, "joint-refined-20032-fees.bin",17724

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 108257336812 := by
  decide +kernel

theorem word_checked : markWord 16 (height 20108) price = 429976491707 :=
  (word_of_scan (Y:=height 20108) (f:=price) (result:=(286837227446,321686354415))
    (small:=108257336812) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323042 := by
  decide +kernel

theorem margin :
    grossWord 445185323042 20108 (height 20108) -
      (429976491707 + squareWords 20032 20108 16 (height 20108) Grid.Q) = 73682920 ∧
    429976491707 + squareWords 20032 20108 16 (height 20108) Grid.Q <
      grossWord 445185323042 20108 (height 20108) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 20032 20108 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^20032)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=20108) (picked:=picked) (price:=price)
    (roughWord:=445185323042) (marks:=429976491707) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row20032
namespace OppermannP2.HalfJoint.RefinedRows.Row20108

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20108

def geometry : Geometry := ⟨1405,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-20108-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-20108-fees.bin",17800

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 20184 pickedAtScore priceAtScore 512 4450 = true :=
  refinedCheckFour% geometry,20184,pickedAtScore,priceAtScore,512,4450

theorem checked : check geometry 20184 picked price 2048 17800 = true :=
  full_of_four geometry (hi:=20184) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 17032 (0,0) (286978725225,321736487080) :=
  refinedFeeScan% suffixInput, "joint-refined-20108-fees.bin",17800

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 108307860124 := by
  decide +kernel

theorem word_checked : markWord 16 (height 20184) price = 430077163865 :=
  (word_of_scan (Y:=height 20184) (f:=price) (result:=(286978725225,321736487080))
    (small:=108307860124) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323047 := by
  decide +kernel

theorem margin :
    grossWord 445185323047 20184 (height 20184) -
      (430077163865 + squareWords 20108 20184 16 (height 20184) Grid.Q) = 30964781 ∧
    430077163865 + squareWords 20108 20184 16 (height 20184) Grid.Q <
      grossWord 445185323047 20184 (height 20184) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 20108 20184 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^20108)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=20184) (picked:=picked) (price:=price)
    (roughWord:=445185323047) (marks:=430077163865) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row20108
namespace OppermannP2.HalfJoint.RefinedRows.Row20184

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20184

def geometry : Geometry := ⟨1386,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-20184-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-20184-fees.bin",17872

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 20256 pickedAtScore priceAtScore 512 4468 = true :=
  refinedCheckFour% geometry,20256,pickedAtScore,priceAtScore,512,4468

theorem checked : check geometry 20256 picked price 2048 17872 = true :=
  full_of_four geometry (hi:=20256) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 17104 (0,0) (287111789626,321684687024) :=
  refinedFeeScan% suffixInput, "joint-refined-20184-fees.bin",17872

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 108355369532 := by
  decide +kernel

theorem word_checked : markWord 16 (height 20256) price = 430072888433 :=
  (word_of_scan (Y:=height 20256) (f:=price) (result:=(287111789626,321684687024))
    (small:=108355369532) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323052 := by
  decide +kernel

theorem margin :
    grossWord 445185323052 20256 (height 20256) -
      (430072888433 + squareWords 20184 20256 16 (height 20256) Grid.Q) = 89736102 ∧
    430072888433 + squareWords 20184 20256 16 (height 20256) Grid.Q <
      grossWord 445185323052 20256 (height 20256) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 20184 20256 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^20184)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=20256) (picked:=picked) (price:=price)
    (roughWord:=445185323052) (marks:=430072888433) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row20184
