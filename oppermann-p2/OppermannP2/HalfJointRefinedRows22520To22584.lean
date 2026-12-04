import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedQuartets

namespace OppermannP2.HalfJoint.RefinedRows.Row22520

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 22520

def geometry : Geometry := ⟨802,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-22520-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-22520-fees.bin",20152

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 22536 pickedAtScore priceAtScore 512 5038 = true :=
  refinedCheckFour% geometry,22536,pickedAtScore,priceAtScore,512,5038

theorem checked : check geometry 22536 picked price 2048 20152 = true :=
  full_of_four geometry (hi:=22536) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 19384 (0,0) (290885407826,321931635197) :=
  refinedFeeScan% suffixInput, "joint-refined-22520-fees.bin",20152

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109700753118 := by
  decide +kernel

theorem word_checked : markWord 16 (height 22536) price = 431665651713 :=
  (word_of_scan (Y:=height 22536) (f:=price) (result:=(290885407826,321931635197))
    (small:=109700753118) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323077 := by
  decide +kernel

theorem margin :
    grossWord 445185323077 22536 (height 22536) -
      (431665651713 + squareWords 22520 22536 16 (height 22536) Grid.Q) = 39844586 ∧
    431665651713 + squareWords 22520 22536 16 (height 22536) Grid.Q <
      grossWord 445185323077 22536 (height 22536) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 22520 22536 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^22520)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=22536) (picked:=picked) (price:=price)
    (roughWord:=445185323077) (marks:=431665651713) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row22520
namespace OppermannP2.HalfJoint.RefinedRows.Row22536

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 22536

def geometry : Geometry := ⟨798,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-22536-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-22536-fees.bin",20168

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 22552 pickedAtScore priceAtScore 512 5042 = true :=
  refinedCheckFour% geometry,22552,pickedAtScore,priceAtScore,512,5042

theorem checked : check geometry 22552 picked price 2048 20168 = true :=
  full_of_four geometry (hi:=22552) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 19400 (0,0) (290909171117,321941826939) :=
  refinedFeeScan% suffixInput, "joint-refined-22536-fees.bin",20168

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109709219498 := by
  decide +kernel

theorem word_checked : markWord 16 (height 22552) price = 431684312553 :=
  (word_of_scan (Y:=height 22552) (f:=price) (result:=(290909171117,321941826939))
    (small:=109709219498) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323077 := by
  decide +kernel

theorem margin :
    grossWord 445185323077 22552 (height 22552) -
      (431684312553 + squareWords 22536 22552 16 (height 22552) Grid.Q) = 30891939 ∧
    431684312553 + squareWords 22536 22552 16 (height 22552) Grid.Q <
      grossWord 445185323077 22552 (height 22552) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 22536 22552 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^22536)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=22552) (picked:=picked) (price:=price)
    (roughWord:=445185323077) (marks:=431684312553) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row22536
namespace OppermannP2.HalfJoint.RefinedRows.Row22552

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 22552

def geometry : Geometry := ⟨794,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-22552-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-22552-fees.bin",20184

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 22568 pickedAtScore priceAtScore 512 5046 = true :=
  refinedCheckFour% geometry,22568,pickedAtScore,priceAtScore,512,5046

theorem checked : check geometry 22568 picked price 2048 20184 = true :=
  full_of_four geometry (hi:=22568) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 19416 (0,0) (290932900295,321951926380) :=
  refinedFeeScan% suffixInput, "joint-refined-22552-fees.bin",20184

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109717673711 := by
  decide +kernel

theorem word_checked : markWord 16 (height 22568) price = 431702868920 :=
  (word_of_scan (Y:=height 22568) (f:=price) (result:=(290932900295,321951926380))
    (small:=109717673711) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323077 := by
  decide +kernel

theorem margin :
    grossWord 445185323077 22568 (height 22568) -
      (431702868920 + squareWords 22552 22568 16 (height 22568) Grid.Q) = 22029792 ∧
    431702868920 + squareWords 22552 22568 16 (height 22568) Grid.Q <
      grossWord 445185323077 22568 (height 22568) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 22552 22568 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^22552)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=22568) (picked:=picked) (price:=price)
    (roughWord:=445185323077) (marks:=431702868920) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row22552
namespace OppermannP2.HalfJoint.RefinedRows.Row22568

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 22568

def geometry : Geometry := ⟨790,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-22568-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-22568-fees.bin",20200

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 22584 pickedAtScore priceAtScore 512 5050 = true :=
  refinedCheckFour% geometry,22584,pickedAtScore,priceAtScore,512,5050

theorem checked : check geometry 22584 picked price 2048 20200 = true :=
  full_of_four geometry (hi:=22584) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 19432 (0,0) (290956595434,321961933759) :=
  refinedFeeScan% suffixInput, "joint-refined-22568-fees.bin",20200

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109726115779 := by
  decide +kernel

theorem word_checked : markWord 16 (height 22584) price = 431721321077 :=
  (word_of_scan (Y:=height 22584) (f:=price) (result:=(290956595434,321961933759))
    (small:=109726115779) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323077 := by
  decide +kernel

theorem margin :
    grossWord 445185323077 22584 (height 22584) -
      (431721321077 + squareWords 22568 22584 16 (height 22584) Grid.Q) = 13257911 ∧
    431721321077 + squareWords 22568 22584 16 (height 22584) Grid.Q <
      grossWord 445185323077 22584 (height 22584) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 22568 22584 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^22568)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=22584) (picked:=picked) (price:=price)
    (roughWord:=445185323077) (marks:=431721321077) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row22568
