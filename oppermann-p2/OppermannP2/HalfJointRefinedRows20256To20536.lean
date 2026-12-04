import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedQuartets

namespace OppermannP2.HalfJoint.RefinedRows.Row20256

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20256

def geometry : Geometry := ⟨1368,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-20256-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-20256-fees.bin",17944

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 20328 pickedAtScore priceAtScore 512 4486 = true :=
  refinedCheckFour% geometry,20328,pickedAtScore,priceAtScore,512,4486

theorem checked : check geometry 20328 picked price 2048 17944 = true :=
  full_of_four geometry (hi:=20328) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 17176 (0,0) (287243935471,321731844863) :=
  refinedFeeScan% suffixInput, "joint-refined-20256-fees.bin",17944

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 108402538498 := by
  decide +kernel

theorem word_checked : markWord 16 (height 20328) price = 430167230349 :=
  (word_of_scan (Y:=height 20328) (f:=price) (result:=(287243935471,321731844863))
    (small:=108402538498) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323056 := by
  decide +kernel

theorem margin :
    grossWord 445185323056 20328 (height 20328) -
      (430167230349 + squareWords 20256 20328 16 (height 20328) Grid.Q) = 49497546 ∧
    430167230349 + squareWords 20256 20328 16 (height 20328) Grid.Q <
      grossWord 445185323056 20328 (height 20328) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 20256 20328 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^20256)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=20328) (picked:=picked) (price:=price)
    (roughWord:=445185323056) (marks:=430167230349) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row20256
namespace OppermannP2.HalfJoint.RefinedRows.Row20328

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20328

def geometry : Geometry := ⟨1350,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-20328-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-20328-fees.bin",18016

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 20400 pickedAtScore priceAtScore 512 4504 = true :=
  refinedCheckFour% geometry,20400,pickedAtScore,priceAtScore,512,4504

theorem checked : check geometry 20400 picked price 2048 18016 = true :=
  full_of_four geometry (hi:=20400) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 17248 (0,0) (287375154131,321778180456) :=
  refinedFeeScan% suffixInput, "joint-refined-20328-fees.bin",18016

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 108449370058 := by
  decide +kernel

theorem word_checked : markWord 16 (height 20400) price = 430260412507 :=
  (word_of_scan (Y:=height 20400) (f:=price) (result:=(287375154131,321778180456))
    (small:=108449370058) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323060 := by
  decide +kernel

theorem margin :
    grossWord 445185323060 20400 (height 20400) -
      (430260412507 + squareWords 20328 20400 16 (height 20400) Grid.Q) = 10030446 ∧
    430260412507 + squareWords 20328 20400 16 (height 20400) Grid.Q <
      grossWord 445185323060 20400 (height 20400) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 20328 20400 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^20328)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=20400) (picked:=picked) (price:=price)
    (roughWord:=445185323060) (marks:=430260412507) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row20328
namespace OppermannP2.HalfJoint.RefinedRows.Row20400

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20400

def geometry : Geometry := ⟨1332,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-20400-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-20400-fees.bin",18084

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 20468 pickedAtScore priceAtScore 512 4521 = true :=
  refinedCheckFour% geometry,20468,pickedAtScore,priceAtScore,512,4521

theorem checked : check geometry 20468 picked price 2048 18084 = true :=
  full_of_four geometry (hi:=20468) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 17316 (0,0) (287498227491,321725088181) :=
  refinedFeeScan% suffixInput, "joint-refined-20400-fees.bin",18084

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 108493292859 := by
  decide +kernel

theorem word_checked : markWord 16 (height 20468) price = 430251257107 :=
  (word_of_scan (Y:=height 20468) (f:=price) (result:=(287498227491,321725088181))
    (small:=108493292859) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323060 := by
  decide +kernel

theorem margin :
    grossWord 445185323060 20468 (height 20468) -
      (430251257107 + squareWords 20400 20468 16 (height 20468) Grid.Q) = 69563943 ∧
    430251257107 + squareWords 20400 20468 16 (height 20468) Grid.Q <
      grossWord 445185323060 20468 (height 20468) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 20400 20468 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^20400)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=20468) (picked:=picked) (price:=price)
    (roughWord:=445185323060) (marks:=430251257107) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row20400
namespace OppermannP2.HalfJoint.RefinedRows.Row20468

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20468

def geometry : Geometry := ⟨1315,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-20468-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-20468-fees.bin",18152

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 20536 pickedAtScore priceAtScore 512 4538 = true :=
  refinedCheckFour% geometry,20536,pickedAtScore,priceAtScore,512,4538

theorem checked : check geometry 20536 picked price 2048 18152 = true :=
  full_of_four geometry (hi:=20536) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 17384 (0,0) (287620501285,321770640134) :=
  refinedFeeScan% suffixInput, "joint-refined-20468-fees.bin",18152

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 108536921144 := by
  decide +kernel

theorem word_checked : markWord 16 (height 20536) price = 430340451327 :=
  (word_of_scan (Y:=height 20536) (f:=price) (result:=(287620501285,321770640134))
    (small:=108536921144) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323062 := by
  decide +kernel

theorem margin :
    grossWord 445185323062 20536 (height 20536) -
      (430340451327 + squareWords 20468 20536 16 (height 20536) Grid.Q) = 30408643 ∧
    430340451327 + squareWords 20468 20536 16 (height 20536) Grid.Q <
      grossWord 445185323062 20536 (height 20536) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 20468 20536 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^20468)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=20536) (picked:=picked) (price:=price)
    (roughWord:=445185323062) (marks:=430340451327) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row20468
