import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedQuartets

namespace OppermannP2.HalfJoint.RefinedRows.Row21748

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 21748

def geometry : Geometry := ⟨995,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-21748-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-21748-fees.bin",19400

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 21784 pickedAtScore priceAtScore 512 4850 = true :=
  refinedCheckFour% geometry,21784,pickedAtScore,priceAtScore,512,4850

theorem checked : check geometry 21784 picked price 2048 19400 = true :=
  full_of_four geometry (hi:=21784) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 18632 (0,0) (289728684960,321855217439) :=
  refinedFeeScan% suffixInput, "joint-refined-21748-fees.bin",19400

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109288589235 := by
  decide +kernel

theorem word_checked : markWord 16 (height 21784) price = 431176937799 :=
  (word_of_scan (Y:=height 21784) (f:=price) (result:=(289728684960,321855217439))
    (small:=109288589235) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323076 := by
  decide +kernel

theorem margin :
    grossWord 445185323076 21784 (height 21784) -
      (431176937799 + squareWords 21748 21784 16 (height 21784) Grid.Q) = 55934956 ∧
    431176937799 + squareWords 21748 21784 16 (height 21784) Grid.Q <
      grossWord 445185323076 21784 (height 21784) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 21748 21784 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^21748)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=21784) (picked:=picked) (price:=price)
    (roughWord:=445185323076) (marks:=431176937799) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row21748
namespace OppermannP2.HalfJoint.RefinedRows.Row21784

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 21784

def geometry : Geometry := ⟨986,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-21784-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-21784-fees.bin",19436

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 21820 pickedAtScore priceAtScore 512 4859 = true :=
  refinedCheckFour% geometry,21820,pickedAtScore,priceAtScore,512,4859

theorem checked : check geometry 21820 picked price 2048 19436 = true :=
  full_of_four geometry (hi:=21820) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 18668 (0,0) (289785896620,321878325467) :=
  refinedFeeScan% suffixInput, "joint-refined-21784-fees.bin",19436

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109308977620 := by
  decide +kernel

theorem word_checked : markWord 16 (height 21820) price = 431220440754 :=
  (word_of_scan (Y:=height 21820) (f:=price) (result:=(289785896620,321878325467))
    (small:=109308977620) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323076 := by
  decide +kernel

theorem margin :
    grossWord 445185323076 21820 (height 21820) -
      (431220440754 + squareWords 21784 21820 16 (height 21820) Grid.Q) = 35811643 ∧
    431220440754 + squareWords 21784 21820 16 (height 21820) Grid.Q <
      grossWord 445185323076 21820 (height 21820) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 21784 21820 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^21784)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=21820) (picked:=picked) (price:=price)
    (roughWord:=445185323076) (marks:=431220440754) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row21784
namespace OppermannP2.HalfJoint.RefinedRows.Row21820

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 21820

def geometry : Geometry := ⟨977,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-21820-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-21820-fees.bin",19472

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 21856 pickedAtScore priceAtScore 512 4868 = true :=
  refinedCheckFour% geometry,21856,pickedAtScore,priceAtScore,512,4868

theorem checked : check geometry 21856 picked price 2048 19472 = true :=
  full_of_four geometry (hi:=21856) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 18704 (0,0) (289842917915,321900995956) :=
  refinedFeeScan% suffixInput, "joint-refined-21820-fees.bin",19472

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109329297837 := by
  decide +kernel

theorem word_checked : markWord 16 (height 21856) price = 431263437980 :=
  (word_of_scan (Y:=height 21856) (f:=price) (result:=(289842917915,321900995956))
    (small:=109329297837) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323076 := by
  decide +kernel

theorem margin :
    grossWord 445185323076 21856 (height 21856) -
      (431263437980 + squareWords 21820 21856 16 (height 21856) Grid.Q) = 16115836 ∧
    431263437980 + squareWords 21820 21856 16 (height 21856) Grid.Q <
      grossWord 445185323076 21856 (height 21856) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 21820 21856 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^21820)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=21856) (picked:=picked) (price:=price)
    (roughWord:=445185323076) (marks:=431263437980) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row21820
namespace OppermannP2.HalfJoint.RefinedRows.Row21856

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 21856

def geometry : Geometry := ⟨968,by decide⟩

def pickedAtScore : ℕ → ℕ := refinedPicks% "joint-refined-21856-stages.bin"

def picked := shareFour pickedAtScore

def quotes : Words := refinedFeeQuotes% "joint-refined-21856-fees.bin",19504

def priceAtScore (k : ℕ) : ℕ := quotes.cell (k-2048)

def price := shareFour priceAtScore

private theorem sampled : checkFour geometry 21888 pickedAtScore priceAtScore 512 4876 = true :=
  refinedCheckFour% geometry,21888,pickedAtScore,priceAtScore,512,4876

theorem checked : check geometry 21888 picked price 2048 19504 = true :=
  full_of_four geometry (hi:=21888) (picked:=pickedAtScore) (price:=priceAtScore)
    (by decide) (by decide) (by decide) sampled

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 18736 (0,0) (289893444680,321836587972) :=
  refinedFeeScan% suffixInput, "joint-refined-21856-fees.bin",19504

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 109347303541 := by
  decide +kernel

theorem word_checked : markWord 16 (height 21888) price = 431217041478 :=
  (word_of_scan (Y:=height 21888) (f:=price) (result:=(289893444680,321836587972))
    (small:=109347303541) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185323076 := by
  decide +kernel

theorem margin :
    grossWord 445185323076 21888 (height 21888) -
      (431217041478 + squareWords 21856 21888 16 (height 21888) Grid.Q) = 83159359 ∧
    431217041478 + squareWords 21856 21888 16 (height 21888) Grid.Q <
      grossWord 445185323076 21888 (height 21888) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 21856 21888 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^21856)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=21888) (picked:=picked) (price:=price)
    (roughWord:=445185323076) (marks:=431217041478) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row21856
