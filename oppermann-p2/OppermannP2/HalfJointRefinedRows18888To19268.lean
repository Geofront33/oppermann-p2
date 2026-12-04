import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedQuartets

namespace OppermannP2.HalfJoint.RefinedRows.Row18888

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18888

def geometry : Geometry := ⟨1710,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-18888-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-18888-fees.bin",16600

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 18984 pickedAtScore priceAtScore 512 4150 = true :=
  refinedCheckFour% geometry,18984,pickedAtScore,priceAtScore,512,4150

theorem checked : check geometry 18984 picked price 2048 16600 = true :=
  full_of_four geometry (hi:=18984) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 15832 (0,0) (284615594439,321522898834) :=
  refinedFeeScan% suffixInput, "joint-refined-18888-fees.bin",16600

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 107462350282 := by
  decide +kernel

theorem word_checked : markWord 16 (height 18984) price = 429017795547 :=
  (word_of_scan (Y:=height 18984) (f:=price) (result:=(284615594439,321522898834))
    (small:=107462350282) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185322794 := by
  decide +kernel

theorem margin :
    grossWord 445185322794 18984 (height 18984) -
      (429017795547 + squareWords 18888 18984 16 (height 18984) Grid.Q) = 120114426 ∧
    429017795547 + squareWords 18888 18984 16 (height 18984) Grid.Q <
      grossWord 445185322794 18984 (height 18984) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 18888 18984 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^18888)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=18984) (picked:=picked) (price:=price)
    (roughWord:=445185322794) (marks:=429017795547) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row18888
namespace OppermannP2.HalfJoint.RefinedRows.Row18984

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18984

def geometry : Geometry := ⟨1686,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-18984-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-18984-fees.bin",16696

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 19080 pickedAtScore priceAtScore 512 4174 = true :=
  refinedCheckFour% geometry,19080,pickedAtScore,priceAtScore,512,4174

theorem checked : check geometry 19080 picked price 2048 16696 = true :=
  full_of_four geometry (hi:=19080) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 15928 (0,0) (284815198224,321585856931) :=
  refinedFeeScan% suffixInput, "joint-refined-18984-fees.bin",16696

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 107533941937 := by
  decide +kernel

theorem word_checked : markWord 16 (height 19080) price = 429152368124 :=
  (word_of_scan (Y:=height 19080) (f:=price) (result:=(284815198224,321585856931))
    (small:=107533941937) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185322837 := by
  decide +kernel

theorem margin :
    grossWord 445185322837 19080 (height 19080) -
      (429152368124 + squareWords 18984 19080 16 (height 19080) Grid.Q) = 67730944 ∧
    429152368124 + squareWords 18984 19080 16 (height 19080) Grid.Q <
      grossWord 445185322837 19080 (height 19080) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 18984 19080 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^18984)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=19080) (picked:=picked) (price:=price)
    (roughWord:=445185322837) (marks:=429152368124) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row18984
namespace OppermannP2.HalfJoint.RefinedRows.Row19080

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 19080

def geometry : Geometry := ⟨1662,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-19080-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-19080-fees.bin",16792

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 19176 pickedAtScore priceAtScore 512 4198 = true :=
  refinedCheckFour% geometry,19176,pickedAtScore,priceAtScore,512,4198

theorem checked : check geometry 19176 picked price 2048 16792 = true :=
  full_of_four geometry (hi:=19176) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 16024 (0,0) (285012903047,321648427195) :=
  refinedFeeScan% suffixInput, "joint-refined-19080-fees.bin",16792

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 107604811909 := by
  decide +kernel

theorem word_checked : markWord 16 (height 19176) price = 429285830968 :=
  (word_of_scan (Y:=height 19176) (f:=price) (result:=(285012903047,321648427195))
    (small:=107604811909) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185322873 := by
  decide +kernel

theorem margin :
    grossWord 445185322873 19176 (height 19176) -
      (429285830968 + squareWords 19080 19176 16 (height 19176) Grid.Q) = 15619594 ∧
    429285830968 + squareWords 19080 19176 16 (height 19176) Grid.Q <
      grossWord 445185322873 19176 (height 19176) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 19080 19176 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^19080)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=19176) (picked:=picked) (price:=price)
    (roughWord:=445185322873) (marks:=429285830968) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row19080
namespace OppermannP2.HalfJoint.RefinedRows.Row19176

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 19176

def geometry : Geometry := ⟨1638,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-19176-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-19176-fees.bin",16884

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 19268 pickedAtScore priceAtScore 512 4221 = true :=
  refinedCheckFour% geometry,19268,pickedAtScore,priceAtScore,512,4221

theorem checked : check geometry 19268 picked price 2048 16884 = true :=
  full_of_four geometry (hi:=19268) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 16116 (0,0) (285200552553,321585925974) :=
  refinedFeeScan% suffixInput, "joint-refined-19176-fees.bin",16884

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 107672058722 := by
  decide +kernel

theorem word_checked : markWord 16 (height 19268) price = 429290598019 :=
  (word_of_scan (Y:=height 19268) (f:=price) (result:=(285200552553,321585925974))
    (small:=107672058722) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185322904 := by
  decide +kernel

theorem margin :
    grossWord 445185322904 19268 (height 19268) -
      (429290598019 + squareWords 19176 19268 16 (height 19268) Grid.Q) = 88040205 ∧
    429290598019 + squareWords 19176 19268 16 (height 19268) Grid.Q <
      grossWord 445185322904 19268 (height 19268) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 19176 19268 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^19176)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=19268) (picked:=picked) (price:=price)
    (roughWord:=445185322904) (marks:=429290598019) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row19176
