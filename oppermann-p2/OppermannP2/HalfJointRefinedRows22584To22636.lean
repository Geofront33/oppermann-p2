import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedQuartets

namespace OppermannP2.HalfJoint.RefinedRows.Row22584

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 22584

def geometry : Geometry := ⟨786,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-22584-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-22584-fees.bin",20216

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 22600 pickedAtScore priceAtScore 512 5054 = true :=
  refinedCheckFour% geometry,22600,pickedAtScore,priceAtScore,512,5054

theorem checked : check geometry 22600 picked price 2048 20216 = true :=
  full_of_four geometry (hi:=22600) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 19448 (0,0) (290980256606,321971871395) :=
  refinedFeeScan% suffixInput, "joint-refined-22584-fees.bin",20216

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109734545707 := by
  decide +kernel

theorem word_checked : markWord 16 (height 22600) price = 431739691347 :=
  (word_of_scan (Y:=height 22600) (f:=price) (result:=(290980256606,321971871395))
    (small:=109734545707) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323077 := by
  decide +kernel

theorem margin :
    grossWord 445185323077 22600 (height 22600) -
      (431739691347 + squareWords 22584 22600 16 (height 22600) Grid.Q) = 4554004 ∧
    431739691347 + squareWords 22584 22600 16 (height 22600) Grid.Q <
      grossWord 445185323077 22600 (height 22600) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 22584 22600 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^22584)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=22600) (picked:=picked) (price:=price)
    (roughWord:=445185323077) (marks:=431739691347) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row22584
namespace OppermannP2.HalfJoint.RefinedRows.Row22600

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 22600

def geometry : Geometry := ⟨782,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-22600-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-22600-fees.bin",20228

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 22612 pickedAtScore priceAtScore 512 5057 = true :=
  refinedCheckFour% geometry,22612,pickedAtScore,priceAtScore,512,5057

theorem checked : check geometry 22612 picked price 2048 20228 = true :=
  full_of_four geometry (hi:=22612) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 19460 (0,0) (290997982126,321901234363) :=
  refinedFeeScan% suffixInput, "joint-refined-22600-fees.bin",20228

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109740860506 := by
  decide +kernel

theorem word_checked : markWord 16 (height 22612) price = 431675371141 :=
  (word_of_scan (Y:=height 22612) (f:=price) (result:=(290997982126,321901234363))
    (small:=109740860506) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323077 := by
  decide +kernel

theorem margin :
    grossWord 445185323077 22612 (height 22612) -
      (431675371141 + squareWords 22600 22612 16 (height 22612) Grid.Q) = 76114870 ∧
    431675371141 + squareWords 22600 22612 16 (height 22612) Grid.Q <
      grossWord 445185323077 22612 (height 22612) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 22600 22612 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^22600)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=22612) (picked:=picked) (price:=price)
    (roughWord:=445185323077) (marks:=431675371141) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row22600
namespace OppermannP2.HalfJoint.RefinedRows.Row22612

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 22612

def geometry : Geometry := ⟨779,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-22612-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-22612-fees.bin",20240

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 22624 pickedAtScore priceAtScore 512 5060 = true :=
  refinedCheckFour% geometry,22624,pickedAtScore,priceAtScore,512,5060

theorem checked : check geometry 22624 picked price 2048 20240 = true :=
  full_of_four geometry (hi:=22624) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 19472 (0,0) (291015686736,321908851090) :=
  refinedFeeScan% suffixInput, "joint-refined-22612-fees.bin",20240

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109747168211 := by
  decide +kernel

theorem word_checked : markWord 16 (height 22624) price = 431689297597 :=
  (word_of_scan (Y:=height 22624) (f:=price) (result:=(291015686736,321908851090))
    (small:=109747168211) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323077 := by
  decide +kernel

theorem margin :
    grossWord 445185323077 22624 (height 22624) -
      (431689297597 + squareWords 22612 22624 16 (height 22624) Grid.Q) = 69421277 ∧
    431689297597 + squareWords 22612 22624 16 (height 22624) Grid.Q <
      grossWord 445185323077 22624 (height 22624) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 22612 22624 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^22612)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=22624) (picked:=picked) (price:=price)
    (roughWord:=445185323077) (marks:=431689297597) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row22612
namespace OppermannP2.HalfJoint.RefinedRows.Row22624

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 22624

def geometry : Geometry := ⟨776,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-22624-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-22624-fees.bin",20252

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 22636 pickedAtScore priceAtScore 512 5063 = true :=
  refinedCheckFour% geometry,22636,pickedAtScore,priceAtScore,512,5063

theorem checked : check geometry 22636 picked price 2048 20252 = true :=
  full_of_four geometry (hi:=22636) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 19484 (0,0) (291033372341,321916509478) :=
  refinedFeeScan% suffixInput, "joint-refined-22624-fees.bin",20252

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109753469113 := by
  decide +kernel

theorem word_checked : markWord 16 (height 22636) price = 431703258910 :=
  (word_of_scan (Y:=height 22636) (f:=price) (result:=(291033372341,321916509478))
    (small:=109753469113) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323077 := by
  decide +kernel

theorem margin :
    grossWord 445185323077 22636 (height 22636) -
      (431703258910 + squareWords 22624 22636 16 (height 22636) Grid.Q) = 62685042 ∧
    431703258910 + squareWords 22624 22636 16 (height 22636) Grid.Q <
      grossWord 445185323077 22636 (height 22636) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 22624 22636 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^22624)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=22636) (picked:=picked) (price:=price)
    (roughWord:=445185323077) (marks:=431703258910) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row22624
