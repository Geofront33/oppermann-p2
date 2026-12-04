import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedQuartets

namespace OppermannP2.HalfJoint.RefinedRows.Row22128

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 22128

def geometry : Geometry := ⟨900,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-22128-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-22128-fees.bin",19772

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 22156 pickedAtScore priceAtScore 512 4943 = true :=
  refinedCheckFour% geometry,22156,pickedAtScore,priceAtScore,512,4943

theorem checked : check geometry 22156 picked price 2048 19772 = true :=
  full_of_four geometry (hi:=22156) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 19004 (0,0) (290310815919,321927114019) :=
  refinedFeeScan% suffixInput, "joint-refined-22128-fees.bin",19772

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109496027589 := by
  decide +kernel

theorem word_checked : markWord 16 (height 22156) price = 431456339301 :=
  (word_of_scan (Y:=height 22156) (f:=price) (result:=(290310815919,321927114019))
    (small:=109496027589) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323076 := by
  decide +kernel

theorem margin :
    grossWord 445185323076 22156 (height 22156) -
      (431456339301 + squareWords 22128 22156 16 (height 22156) Grid.Q) = 14402910 ∧
    431456339301 + squareWords 22128 22156 16 (height 22156) Grid.Q <
      grossWord 445185323076 22156 (height 22156) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 22128 22156 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^22128)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=22156) (picked:=picked) (price:=price)
    (roughWord:=445185323076) (marks:=431456339301) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row22128
namespace OppermannP2.HalfJoint.RefinedRows.Row22156

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 22156

def geometry : Geometry := ⟨893,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-22156-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-22156-fees.bin",19796

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 22180 pickedAtScore priceAtScore 512 4949 = true :=
  refinedCheckFour% geometry,22180,pickedAtScore,priceAtScore,512,4949

theorem checked : check geometry 22180 picked price 2048 19796 = true :=
  full_of_four geometry (hi:=22180) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 19028 (0,0) (290347696015,321860800801) :=
  refinedFeeScan% suffixInput, "joint-refined-22156-fees.bin",19796

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109509168463 := by
  decide +kernel

theorem word_checked : markWord 16 (height 22180) price = 431403171174 :=
  (word_of_scan (Y:=height 22180) (f:=price) (result:=(290347696015,321860800801))
    (small:=109509168463) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323076 := by
  decide +kernel

theorem margin :
    grossWord 445185323076 22180 (height 22180) -
      (431403171174 + squareWords 22156 22180 16 (height 22180) Grid.Q) = 82639244 ∧
    431403171174 + squareWords 22156 22180 16 (height 22180) Grid.Q <
      grossWord 445185323076 22180 (height 22180) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 22156 22180 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^22156)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=22180) (picked:=picked) (price:=price)
    (roughWord:=445185323076) (marks:=431403171174) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row22156
namespace OppermannP2.HalfJoint.RefinedRows.Row22180

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 22180

def geometry : Geometry := ⟨887,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-22180-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-22180-fees.bin",19812

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 22196 pickedAtScore priceAtScore 512 4953 = true :=
  refinedCheckFour% geometry,22196,pickedAtScore,priceAtScore,512,4953

theorem checked : check geometry 22196 picked price 2048 19812 = true :=
  full_of_four geometry (hi:=22196) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 19044 (0,0) (290372239512,321708972587) :=
  refinedFeeScan% suffixInput, "joint-refined-22180-fees.bin",19812

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109517913386 := by
  decide +kernel

theorem word_checked : markWord 16 (height 22196) price = 431260090690 :=
  (word_of_scan (Y:=height 22196) (f:=price) (result:=(290372239512,321708972587))
    (small:=109517913386) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323076 := by
  decide +kernel

theorem margin :
    grossWord 445185323076 22196 (height 22196) -
      (431260090690 + squareWords 22180 22196 16 (height 22196) Grid.Q) = 235746819 ∧
    431260090690 + squareWords 22180 22196 16 (height 22196) Grid.Q <
      grossWord 445185323076 22196 (height 22196) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 22180 22196 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^22180)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=22196) (picked:=picked) (price:=price)
    (roughWord:=445185323076) (marks:=431260090690) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row22180
