import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedQuartets

namespace OppermannP2.HalfJoint.RefinedRows.Row21888

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 21888

def geometry : Geometry := ⟨960,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-21888-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-21888-fees.bin",19536

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 21920 pickedAtScore priceAtScore 512 4884 = true :=
  refinedCheckFour% geometry,21920,pickedAtScore,priceAtScore,512,4884

theorem checked : check geometry 21920 picked price 2048 19536 = true :=
  full_of_four geometry (hi:=21920) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 18768 (0,0) (289943822269,321857496801) :=
  refinedFeeScan% suffixInput, "joint-refined-21888-fees.bin",19536

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109365255656 := by
  decide +kernel

theorem word_checked : markWord 16 (height 21920) price = 431255908183 :=
  (word_of_scan (Y:=height 21920) (f:=price) (result:=(289943822269,321857496801))
    (small:=109365255656) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323076 := by
  decide +kernel

theorem margin :
    grossWord 445185323076 21920 (height 21920) -
      (431255908183 + squareWords 21888 21920 16 (height 21920) Grid.Q) = 64878455 ∧
    431255908183 + squareWords 21888 21920 16 (height 21920) Grid.Q <
      grossWord 445185323076 21920 (height 21920) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 21888 21920 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^21888)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=21920) (picked:=picked) (price:=price)
    (roughWord:=445185323076) (marks:=431255908183) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row21888
namespace OppermannP2.HalfJoint.RefinedRows.Row21920

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 21920

def geometry : Geometry := ⟨952,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-21920-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-21920-fees.bin",19568

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 21952 pickedAtScore priceAtScore 512 4892 = true :=
  refinedCheckFour% geometry,21952,pickedAtScore,priceAtScore,512,4892

theorem checked : check geometry 21952 picked price 2048 19568 = true :=
  full_of_four geometry (hi:=21952) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 18800 (0,0) (289994051443,321878719679) :=
  refinedFeeScan% suffixInput, "joint-refined-21920-fees.bin",19568

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109383154642 := by
  decide +kernel

theorem word_checked : markWord 16 (height 21952) price = 431295035791 :=
  (word_of_scan (Y:=height 21952) (f:=price) (result:=(289994051443,321878719679))
    (small:=109383154642) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323076 := by
  decide +kernel

theorem margin :
    grossWord 445185323076 21952 (height 21952) -
      (431295035791 + squareWords 21920 21952 16 (height 21952) Grid.Q) = 46275697 ∧
    431295035791 + squareWords 21920 21952 16 (height 21952) Grid.Q <
      grossWord 445185323076 21952 (height 21952) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 21920 21952 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^21920)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=21952) (picked:=picked) (price:=price)
    (roughWord:=445185323076) (marks:=431295035791) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row21920
namespace OppermannP2.HalfJoint.RefinedRows.Row21952

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 21952

def geometry : Geometry := ⟨944,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-21952-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-21952-fees.bin",19600

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 21984 pickedAtScore priceAtScore 512 4900 = true :=
  refinedCheckFour% geometry,21984,pickedAtScore,priceAtScore,512,4900

theorem checked : check geometry 21984 picked price 2048 19600 = true :=
  full_of_four geometry (hi:=21984) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 18832 (0,0) (290044132835,321900090323) :=
  refinedFeeScan% suffixInput, "joint-refined-21952-fees.bin",19600

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109401000756 := by
  decide +kernel

theorem word_checked : markWord 16 (height 21984) price = 431334258276 :=
  (word_of_scan (Y:=height 21984) (f:=price) (result:=(290044132835,321900090323))
    (small:=109401000756) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323076 := by
  decide +kernel

theorem margin :
    grossWord 445185323076 21984 (height 21984) -
      (431334258276 + squareWords 21952 21984 16 (height 21984) Grid.Q) = 27517383 ∧
    431334258276 + squareWords 21952 21984 16 (height 21984) Grid.Q <
      grossWord 445185323076 21984 (height 21984) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 21952 21984 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^21952)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=21984) (picked:=picked) (price:=price)
    (roughWord:=445185323076) (marks:=431334258276) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row21952
namespace OppermannP2.HalfJoint.RefinedRows.Row21984

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 21984

def geometry : Geometry := ⟨936,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-21984-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-21984-fees.bin",19632

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 22016 pickedAtScore priceAtScore 512 4908 = true :=
  refinedCheckFour% geometry,22016,pickedAtScore,priceAtScore,512,4908

theorem checked : check geometry 22016 picked price 2048 19632 = true :=
  full_of_four geometry (hi:=22016) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 18864 (0,0) (290094067082,321921098056) :=
  refinedFeeScan% suffixInput, "joint-refined-21984-fees.bin",19632

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109418794226 := by
  decide +kernel

theorem word_checked : markWord 16 (height 22016) price = 431373065189 :=
  (word_of_scan (Y:=height 22016) (f:=price) (result:=(290094067082,321921098056))
    (small:=109418794226) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323076 := by
  decide +kernel

theorem margin :
    grossWord 445185323076 22016 (height 22016) -
      (431373065189 + squareWords 21984 22016 16 (height 22016) Grid.Q) = 9114230 ∧
    431373065189 + squareWords 21984 22016 16 (height 22016) Grid.Q <
      grossWord 445185323076 22016 (height 22016) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 21984 22016 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^21984)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=22016) (picked:=picked) (price:=price)
    (roughWord:=445185323076) (marks:=431373065189) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row21984
