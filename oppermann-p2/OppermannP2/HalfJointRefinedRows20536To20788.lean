import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedQuartets

namespace OppermannP2.HalfJoint.RefinedRows.Row20536

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20536

def geometry : Geometry := ⟨1298,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-20536-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-20536-fees.bin",18216

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 20600 pickedAtScore priceAtScore 512 4554 = true :=
  refinedCheckFour% geometry,20600,pickedAtScore,priceAtScore,512,4554

theorem checked : check geometry 20600 picked price 2048 18216 = true :=
  full_of_four geometry (hi:=20600) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 17448 (0,0) (287734837123,321714237939) :=
  refinedFeeScan% suffixInput, "joint-refined-20536-fees.bin",18216

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 108577716067 := by
  decide +kernel

theorem word_checked : markWord 16 (height 20600) price = 430324857130 :=
  (word_of_scan (Y:=height 20600) (f:=price) (result:=(287734837123,321714237939))
    (small:=108577716067) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323066 := by
  decide +kernel

theorem margin :
    grossWord 445185323066 20600 (height 20600) -
      (430324857130 + squareWords 20536 20600 16 (height 20600) Grid.Q) = 92791515 ∧
    430324857130 + squareWords 20536 20600 16 (height 20600) Grid.Q <
      grossWord 445185323066 20600 (height 20600) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 20536 20600 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^20536)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=20600) (picked:=picked) (price:=price)
    (roughWord:=445185323066) (marks:=430324857130) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row20536
namespace OppermannP2.HalfJoint.RefinedRows.Row20600

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20600

def geometry : Geometry := ⟨1282,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-20600-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-20600-fees.bin",18280

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 20664 pickedAtScore priceAtScore 512 4570 = true :=
  refinedCheckFour% geometry,20664,pickedAtScore,priceAtScore,512,4570

theorem checked : check geometry 20664 picked price 2048 18280 = true :=
  full_of_four geometry (hi:=20664) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 17512 (0,0) (287848476054,321756079529) :=
  refinedFeeScan% suffixInput, "joint-refined-20600-fees.bin",18280

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 108618255014 := by
  decide +kernel

theorem word_checked : markWord 16 (height 20664) price = 430407250662 :=
  (word_of_scan (Y:=height 20664) (f:=price) (result:=(287848476054,321756079529))
    (small:=108618255014) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323067 := by
  decide +kernel

theorem margin :
    grossWord 445185323067 20664 (height 20664) -
      (430407250662 + squareWords 20600 20664 16 (height 20664) Grid.Q) = 56892039 ∧
    430407250662 + squareWords 20600 20664 16 (height 20664) Grid.Q <
      grossWord 445185323067 20664 (height 20664) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 20600 20664 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^20600)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=20664) (picked:=picked) (price:=price)
    (roughWord:=445185323067) (marks:=430407250662) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row20600
namespace OppermannP2.HalfJoint.RefinedRows.Row20664

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20664

def geometry : Geometry := ⟨1266,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-20664-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-20664-fees.bin",18344

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 20728 pickedAtScore priceAtScore 512 4586 = true :=
  refinedCheckFour% geometry,20728,pickedAtScore,priceAtScore,512,4586

theorem checked : check geometry 20728 picked price 2048 18344 = true :=
  full_of_four geometry (hi:=20728) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 17576 (0,0) (287961413389,321799279072) :=
  refinedFeeScan% suffixInput, "joint-refined-20664-fees.bin",18344

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 108658540084 := by
  decide +kernel

theorem word_checked : markWord 16 (height 20728) price = 430490748189 :=
  (word_of_scan (Y:=height 20728) (f:=price) (result:=(287961413389,321799279072))
    (small:=108658540084) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323068 := by
  decide +kernel

theorem margin :
    grossWord 445185323068 20728 (height 20728) -
      (430490748189 + squareWords 20664 20728 16 (height 20728) Grid.Q) = 19596727 ∧
    430490748189 + squareWords 20664 20728 16 (height 20728) Grid.Q <
      grossWord 445185323068 20728 (height 20728) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 20664 20728 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^20664)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=20728) (picked:=picked) (price:=price)
    (roughWord:=445185323068) (marks:=430490748189) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row20664
namespace OppermannP2.HalfJoint.RefinedRows.Row20728

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20728

def geometry : Geometry := ⟨1250,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-20728-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-20728-fees.bin",18404

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 20788 pickedAtScore priceAtScore 512 4601 = true :=
  refinedCheckFour% geometry,20788,pickedAtScore,priceAtScore,512,4601

theorem checked : check geometry 20788 picked price 2048 18404 = true :=
  full_of_four geometry (hi:=20788) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 17636 (0,0) (288066652992,321743580044) :=
  refinedFeeScan% suffixInput, "joint-refined-20728-fees.bin",18404

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 108696078750 := by
  decide +kernel

theorem word_checked : markWord 16 (height 20788) price = 430472599862 :=
  (word_of_scan (Y:=height 20788) (f:=price) (result:=(288066652992,321743580044))
    (small:=108696078750) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323069 := by
  decide +kernel

theorem margin :
    grossWord 445185323069 20788 (height 20788) -
      (430472599862 + squareWords 20728 20788 16 (height 20788) Grid.Q) = 80797015 ∧
    430472599862 + squareWords 20728 20788 16 (height 20788) Grid.Q <
      grossWord 445185323069 20788 (height 20788) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 20728 20788 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^20728)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=20788) (picked:=picked) (price:=price)
    (roughWord:=445185323069) (marks:=430472599862) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row20728
