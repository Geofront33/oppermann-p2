import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedQuartets

namespace OppermannP2.HalfJoint.RefinedRows.Row22376

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 22376

def geometry : Geometry := ⟨838,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-22376-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-22376-fees.bin",20012

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 22396 pickedAtScore priceAtScore 512 5003 = true :=
  refinedCheckFour% geometry,22396,pickedAtScore,priceAtScore,512,5003

theorem checked : check geometry 22396 picked price 2048 20012 = true :=
  full_of_four geometry (hi:=22396) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 19244 (0,0) (290676011298,321919564016) :=
  refinedFeeScan% suffixInput, "joint-refined-22376-fees.bin",20012

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109626148174 := by
  decide +kernel

theorem word_checked : markWord 16 (height 22396) price = 431578951644 :=
  (word_of_scan (Y:=height 22396) (f:=price) (result:=(290676011298,321919564016))
    (small:=109626148174) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323076 := by
  decide +kernel

theorem margin :
    grossWord 445185323076 22396 (height 22396) -
      (431578951644 + squareWords 22376 22396 16 (height 22396) Grid.Q) = 40997249 ∧
    431578951644 + squareWords 22376 22396 16 (height 22396) Grid.Q <
      grossWord 445185323076 22396 (height 22396) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 22376 22396 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^22376)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=22396) (picked:=picked) (price:=price)
    (roughWord:=445185323076) (marks:=431578951644) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row22376
namespace OppermannP2.HalfJoint.RefinedRows.Row22396

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 22396

def geometry : Geometry := ⟨833,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-22396-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-22396-fees.bin",20032

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 22416 pickedAtScore priceAtScore 512 5008 = true :=
  refinedCheckFour% geometry,22416,pickedAtScore,priceAtScore,512,5008

theorem checked : check geometry 22416 picked price 2048 20032 = true :=
  full_of_four geometry (hi:=22416) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 19264 (0,0) (290706086921,321932486381) :=
  refinedFeeScan% suffixInput, "joint-refined-22396-fees.bin",20032

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109636863870 := by
  decide +kernel

theorem word_checked : markWord 16 (height 22416) price = 431602593144 :=
  (word_of_scan (Y:=height 22416) (f:=price) (result:=(290706086921,321932486381))
    (small:=109636863870) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323076 := by
  decide +kernel

theorem margin :
    grossWord 445185323076 22416 (height 22416) -
      (431602593144 + squareWords 22396 22416 16 (height 22416) Grid.Q) = 29643225 ∧
    431602593144 + squareWords 22396 22416 16 (height 22416) Grid.Q <
      grossWord 445185323076 22416 (height 22416) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 22396 22416 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^22396)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=22416) (picked:=picked) (price:=price)
    (roughWord:=445185323076) (marks:=431602593144) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row22396
namespace OppermannP2.HalfJoint.RefinedRows.Row22416

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 22416

def geometry : Geometry := ⟨828,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-22416-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-22416-fees.bin",20052

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 22436 pickedAtScore priceAtScore 512 5013 = true :=
  refinedCheckFour% geometry,22436,pickedAtScore,priceAtScore,512,5013

theorem checked : check geometry 22436 picked price 2048 20052 = true :=
  full_of_four geometry (hi:=22436) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 19284 (0,0) (290736108276,321945525623) :=
  refinedFeeScan% suffixInput, "joint-refined-22416-fees.bin",20052

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109647560190 := by
  decide +kernel

theorem word_checked : markWord 16 (height 22436) price = 431626332139 :=
  (word_of_scan (Y:=height 22436) (f:=price) (result:=(290736108276,321945525623))
    (small:=109647560190) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323076 := by
  decide +kernel

theorem margin :
    grossWord 445185323076 22436 (height 22436) -
      (431626332139 + squareWords 22416 22436 16 (height 22436) Grid.Q) = 18169467 ∧
    431626332139 + squareWords 22416 22436 16 (height 22436) Grid.Q <
      grossWord 445185323076 22436 (height 22436) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 22416 22436 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^22416)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=22436) (picked:=picked) (price:=price)
    (roughWord:=445185323076) (marks:=431626332139) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row22416
namespace OppermannP2.HalfJoint.RefinedRows.Row22436

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 22436

def geometry : Geometry := ⟨823,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-22436-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-22436-fees.bin",20072

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 22456 pickedAtScore priceAtScore 512 5018 = true :=
  refinedCheckFour% geometry,22456,pickedAtScore,priceAtScore,512,5018

theorem checked : check geometry 22456 picked price 2048 20072 = true :=
  full_of_four geometry (hi:=22456) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 19304 (0,0) (290766075508,321958683732) :=
  refinedFeeScan% suffixInput, "joint-refined-22436-fees.bin",20072

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109658237171 := by
  decide +kernel

theorem word_checked : markWord 16 (height 22456) price = 431650170656 :=
  (word_of_scan (Y:=height 22456) (f:=price) (result:=(290766075508,321958683732))
    (small:=109658237171) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323076 := by
  decide +kernel

theorem margin :
    grossWord 445185323076 22456 (height 22456) -
      (431650170656 + squareWords 22436 22456 16 (height 22456) Grid.Q) = 6574008 ∧
    431650170656 + squareWords 22436 22456 16 (height 22456) Grid.Q <
      grossWord 445185323076 22456 (height 22456) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 22436 22456 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^22436)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=22456) (picked:=picked) (price:=price)
    (roughWord:=445185323076) (marks:=431650170656) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row22436
