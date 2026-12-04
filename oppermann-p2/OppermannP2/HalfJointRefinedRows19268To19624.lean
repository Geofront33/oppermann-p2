import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedQuartets

namespace OppermannP2.HalfJoint.RefinedRows.Row19268

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 19268

def geometry : Geometry := ⟨1615,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-19268-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-19268-fees.bin",16976

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 19360 pickedAtScore priceAtScore 512 4244 = true :=
  refinedCheckFour% geometry,19360,pickedAtScore,priceAtScore,512,4244

theorem checked : check geometry 19360 picked price 2048 16976 = true :=
  full_of_four geometry (hi:=19360) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 16208 (0,0) (285386546934,321645241202) :=
  refinedFeeScan% suffixInput, "joint-refined-19268-fees.bin",16976

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 107738663733 := by
  decide +kernel

theorem word_checked : markWord 16 (height 19360) price = 429416539526 :=
  (word_of_scan (Y:=height 19360) (f:=price) (result:=(285386546934,321645241202))
    (small:=107738663733) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185322929 := by
  decide +kernel

theorem margin :
    grossWord 445185322929 19360 (height 19360) -
      (429416539526 + squareWords 19268 19360 16 (height 19360) Grid.Q) = 38539796 ∧
    429416539526 + squareWords 19268 19360 16 (height 19360) Grid.Q <
      grossWord 445185322929 19360 (height 19360) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 19268 19360 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^19268)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=19360) (picked:=picked) (price:=price)
    (roughWord:=445185322929) (marks:=429416539526) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row19268
namespace OppermannP2.HalfJoint.RefinedRows.Row19360

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 19360

def geometry : Geometry := ⟨1592,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-19360-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-19360-fees.bin",17064

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 19448 pickedAtScore priceAtScore 512 4266 = true :=
  refinedCheckFour% geometry,19448,pickedAtScore,priceAtScore,512,4266

theorem checked : check geometry 19448 picked price 2048 17064 = true :=
  full_of_four geometry (hi:=19448) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 16296 (0,0) (285562824934,321583242569) :=
  refinedFeeScan% suffixInput, "joint-refined-19360-fees.bin",17064

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 107801775914 := by
  decide +kernel

theorem word_checked : markWord 16 (height 19448) price = 429417673232 :=
  (word_of_scan (Y:=height 19448) (f:=price) (result:=(285562824934,321583242569))
    (small:=107801775914) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185322953 := by
  decide +kernel

theorem margin :
    grossWord 445185322953 19448 (height 19448) -
      (429417673232 + squareWords 19360 19448 16 (height 19448) Grid.Q) = 109835029 ∧
    429417673232 + squareWords 19360 19448 16 (height 19448) Grid.Q <
      grossWord 445185322953 19448 (height 19448) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 19360 19448 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^19360)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=19448) (picked:=picked) (price:=price)
    (roughWord:=445185322953) (marks:=429417673232) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row19360
namespace OppermannP2.HalfJoint.RefinedRows.Row19448

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 19448

def geometry : Geometry := ⟨1570,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-19448-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-19448-fees.bin",17152

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 19536 pickedAtScore priceAtScore 512 4288 = true :=
  refinedCheckFour% geometry,19536,pickedAtScore,priceAtScore,512,4288

theorem checked : check geometry 19536 picked price 2048 17152 = true :=
  full_of_four geometry (hi:=19536) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 16384 (0,0) (285737611845,321642861568) :=
  refinedFeeScan% suffixInput, "joint-refined-19448-fees.bin",17152

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 107864316116 := by
  decide +kernel

theorem word_checked : markWord 16 (height 19536) price = 429539852420 :=
  (word_of_scan (Y:=height 19536) (f:=price) (result:=(285737611845,321642861568))
    (small:=107864316116) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185322977 := by
  decide +kernel

theorem margin :
    grossWord 445185322977 19536 (height 19536) -
      (429539852420 + squareWords 19448 19536 16 (height 19536) Grid.Q) = 59420848 ∧
    429539852420 + squareWords 19448 19536 16 (height 19536) Grid.Q <
      grossWord 445185322977 19536 (height 19536) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 19448 19536 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^19448)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=19536) (picked:=picked) (price:=price)
    (roughWord:=445185322977) (marks:=429539852420) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row19448
namespace OppermannP2.HalfJoint.RefinedRows.Row19536

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 19536

def geometry : Geometry := ⟨1548,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-19536-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-19536-fees.bin",17240

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 19624 pickedAtScore priceAtScore 512 4310 = true :=
  refinedCheckFour% geometry,19624,pickedAtScore,priceAtScore,512,4310

theorem checked : check geometry 19624 picked price 2048 17240 = true :=
  full_of_four geometry (hi:=19624) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 16472 (0,0) (285910875859,321699309830) :=
  refinedFeeScan% suffixInput, "joint-refined-19536-fees.bin",17240

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 107926289644 := by
  decide +kernel

theorem word_checked : markWord 16 (height 19624) price = 429658294024 :=
  (word_of_scan (Y:=height 19624) (f:=price) (result:=(285910875859,321699309830))
    (small:=107926289644) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185322994 := by
  decide +kernel

theorem margin :
    grossWord 445185322994 19624 (height 19624) -
      (429658294024 + squareWords 19536 19624 16 (height 19624) Grid.Q) = 12089400 ∧
    429658294024 + squareWords 19536 19624 16 (height 19624) Grid.Q <
      grossWord 445185322994 19624 (height 19624) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 19536 19624 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^19536)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=19624) (picked:=picked) (price:=price)
    (roughWord:=445185322994) (marks:=429658294024) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row19536
