import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedQuartets

namespace OppermannP2.HalfJoint.RefinedRows.Row19624

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 19624

def geometry : Geometry := ⟨1526,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-19624-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-19624-fees.bin",17324

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 19708 pickedAtScore priceAtScore 512 4331 = true :=
  refinedCheckFour% geometry,19708,pickedAtScore,priceAtScore,512,4331

theorem checked : check geometry 19708 picked price 2048 17324 = true :=
  full_of_four geometry (hi:=19708) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 16556 (0,0) (286074826245,321637995096) :=
  refinedFeeScan% suffixInput, "joint-refined-19624-fees.bin",17324

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 107984923017 := by
  decide +kernel

theorem word_checked : markWord 16 (height 19708) price = 429655631411 :=
  (word_of_scan (Y:=height 19708) (f:=price) (result:=(286074826245,321637995096))
    (small:=107984923017) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323004 := by
  decide +kernel

theorem margin :
    grossWord 445185323004 19708 (height 19708) -
      (429655631411 + squareWords 19624 19708 16 (height 19708) Grid.Q) = 82027210 ∧
    429655631411 + squareWords 19624 19708 16 (height 19708) Grid.Q <
      grossWord 445185323004 19708 (height 19708) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 19624 19708 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^19624)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=19708) (picked:=picked) (price:=price)
    (roughWord:=445185323004) (marks:=429655631411) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row19624
namespace OppermannP2.HalfJoint.RefinedRows.Row19708

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 19708

def geometry : Geometry := ⟨1505,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-19708-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-19708-fees.bin",17408

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 19792 pickedAtScore priceAtScore 512 4352 = true :=
  refinedCheckFour% geometry,19792,pickedAtScore,priceAtScore,512,4352

theorem checked : check geometry 19792 picked price 2048 17408 = true :=
  full_of_four geometry (hi:=19792) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 16640 (0,0) (286237450042,321694523690) :=
  refinedFeeScan% suffixInput, "joint-refined-19708-fees.bin",17408

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 108043054560 := by
  decide +kernel

theorem word_checked : markWord 16 (height 19792) price = 429770310144 :=
  (word_of_scan (Y:=height 19792) (f:=price) (result:=(286237450042,321694523690))
    (small:=108043054560) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323012 := by
  decide +kernel

theorem margin :
    grossWord 445185323012 19792 (height 19792) -
      (429770310144 + squareWords 19708 19792 16 (height 19792) Grid.Q) = 34042760 ∧
    429770310144 + squareWords 19708 19792 16 (height 19792) Grid.Q <
      grossWord 445185323012 19792 (height 19792) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 19708 19792 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^19708)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=19792) (picked:=picked) (price:=price)
    (roughWord:=445185323012) (marks:=429770310144) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row19708
namespace OppermannP2.HalfJoint.RefinedRows.Row19792

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 19792

def geometry : Geometry := ⟨1484,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-19792-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-19792-fees.bin",17488

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 19872 pickedAtScore priceAtScore 512 4372 = true :=
  refinedCheckFour% geometry,19872,pickedAtScore,priceAtScore,512,4372

theorem checked : check geometry 19872 picked price 2048 17488 = true :=
  full_of_four geometry (hi:=19872) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 16720 (0,0) (286391051238,321633649632) :=
  refinedFeeScan% suffixInput, "joint-refined-19792-fees.bin",17488

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 108097954698 := by
  decide +kernel

theorem word_checked : markWord 16 (height 19872) price = 429764353789 :=
  (word_of_scan (Y:=height 19872) (f:=price) (result:=(286391051238,321633649632))
    (small:=108097954698) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323025 := by
  decide +kernel

theorem margin :
    grossWord 445185323025 19872 (height 19872) -
      (429764353789 + squareWords 19792 19872 16 (height 19872) Grid.Q) = 102984263 ∧
    429764353789 + squareWords 19792 19872 16 (height 19872) Grid.Q <
      grossWord 445185323025 19872 (height 19872) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 19792 19872 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^19792)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=19872) (picked:=picked) (price:=price)
    (roughWord:=445185323025) (marks:=429764353789) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row19792
namespace OppermannP2.HalfJoint.RefinedRows.Row19872

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 19872

def geometry : Geometry := ⟨1464,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-19872-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-19872-fees.bin",17568

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 19952 pickedAtScore priceAtScore 512 4392 = true :=
  refinedCheckFour% geometry,19952,pickedAtScore,priceAtScore,512,4392

theorem checked : check geometry 19952 picked price 2048 17568 = true :=
  full_of_four geometry (hi:=19952) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 16800 (0,0) (286543469575,321687278130) :=
  refinedFeeScan% suffixInput, "joint-refined-19872-fees.bin",17568

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 108152410465 := by
  decide +kernel

theorem word_checked : markWord 16 (height 19952) price = 429872455483 :=
  (word_of_scan (Y:=height 19952) (f:=price) (result:=(286543469575,321687278130))
    (small:=108152410465) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323032 := by
  decide +kernel

theorem margin :
    grossWord 445185323032 19952 (height 19952) -
      (429872455483 + squareWords 19872 19952 16 (height 19952) Grid.Q) = 57353966 ∧
    429872455483 + squareWords 19872 19952 16 (height 19952) Grid.Q <
      grossWord 445185323032 19952 (height 19952) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 19872 19952 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^19872)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=19952) (picked:=picked) (price:=price)
    (roughWord:=445185323032) (marks:=429872455483) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row19872
