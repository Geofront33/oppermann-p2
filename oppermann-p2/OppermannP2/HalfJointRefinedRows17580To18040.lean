import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedFamilyReplay

namespace OppermannP2.HalfJoint.RefinedRows.Row17580

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 17580

def geometry : Geometry := ⟨2037,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-17580-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-17580-fees.bin",15312

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 17696 picked price 2048 15312 = true :=
  refinedCheck% geometry,17696,picked,price,2048,15312

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 14544 (0,0) (281748485110,321362871409) :=
  refinedFeeScan% suffixInput, "joint-refined-17580-fees.bin",15312

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 106416283791 := by
  decide +kernel

theorem word_checked : markWord 16 (height 17696) price = 427811373771 :=
  (word_of_scan (Y:=height 17696) (f:=price) (result:=(281748485110,321362871409))
    (small:=106416283791) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185320326 := by
  decide +kernel

theorem margin :
    grossWord 445185320326 17696 (height 17696) -
      (427811373771 + squareWords 17580 17696 16 (height 17696) Grid.Q) = 135919329 ∧
    427811373771 + squareWords 17580 17696 16 (height 17696) Grid.Q <
      grossWord 445185320326 17696 (height 17696) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 17580 17696 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^17580)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=17696) (picked:=picked) (price:=price)
    (roughWord:=445185320326) (marks:=427811373771) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row17580
namespace OppermannP2.HalfJoint.RefinedRows.Row17696

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 17696

def geometry : Geometry := ⟨2008,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-17696-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-17696-fees.bin",15428

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 17812 picked price 2048 15428 = true :=
  refinedCheck% geometry,17812,picked,price,2048,15428

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 14660 (0,0) (282021486817,321438017601) :=
  refinedFeeScan% suffixInput, "joint-refined-17696-fees.bin",15428

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 106515710152 := by
  decide +kernel

theorem word_checked : markWord 16 (height 17812) price = 427985977542 :=
  (word_of_scan (Y:=height 17812) (f:=price) (result:=(282021486817,321438017601))
    (small:=106515710152) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185320823 := by
  decide +kernel

theorem margin :
    grossWord 445185320823 17812 (height 17812) -
      (427985977542 + squareWords 17696 17812 16 (height 17812) Grid.Q) = 75736451 ∧
    427985977542 + squareWords 17696 17812 16 (height 17812) Grid.Q <
      grossWord 445185320823 17812 (height 17812) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 17696 17812 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^17696)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=17812) (picked:=picked) (price:=price)
    (roughWord:=445185320823) (marks:=427985977542) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row17696
namespace OppermannP2.HalfJoint.RefinedRows.Row17812

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 17812

def geometry : Geometry := ⟨1979,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-17812-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-17812-fees.bin",15544

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 17928 picked price 2048 15544 = true :=
  refinedCheck% geometry,17928,picked,price,2048,15544

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 14776 (0,0) (282291554751,321511719220) :=
  refinedFeeScan% suffixInput, "joint-refined-17812-fees.bin",15544

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 106613869998 := by
  decide +kernel

theorem word_checked : markWord 16 (height 17928) price = 428157869890 :=
  (word_of_scan (Y:=height 17928) (f:=price) (result:=(282291554751,321511719220))
    (small:=106613869998) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185321227 := by
  decide +kernel

theorem margin :
    grossWord 445185321227 17928 (height 17928) -
      (428157869890 + squareWords 17812 17928 16 (height 17928) Grid.Q) = 16755951 ∧
    428157869890 + squareWords 17812 17928 16 (height 17928) Grid.Q <
      grossWord 445185321227 17928 (height 17928) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 17812 17928 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^17812)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=17928) (picked:=picked) (price:=price)
    (roughWord:=445185321227) (marks:=428157869890) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row17812
namespace OppermannP2.HalfJoint.RefinedRows.Row17928

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 17928

def geometry : Geometry := ⟨1950,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-17928-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-17928-fees.bin",15656

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 18040 picked price 2048 15656 = true :=
  refinedCheck% geometry,18040,picked,price,2048,15656

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 14888 (0,0) (282549328613,321425398837) :=
  refinedFeeScan% suffixInput, "joint-refined-17928-fees.bin",15656

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 106707451169 := by
  decide +kernel

theorem word_checked : markWord 16 (height 18040) price = 428165160155 :=
  (word_of_scan (Y:=height 18040) (f:=price) (result:=(282549328613,321425398837))
    (small:=106707451169) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185321568 := by
  decide +kernel

theorem margin :
    grossWord 445185321568 18040 (height 18040) -
      (428165160155 + squareWords 17928 18040 16 (height 18040) Grid.Q) = 117079993 ∧
    428165160155 + squareWords 17928 18040 16 (height 18040) Grid.Q <
      grossWord 445185321568 18040 (height 18040) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 17928 18040 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^17928)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=18040) (picked:=picked) (price:=price)
    (roughWord:=445185321568) (marks:=428165160155) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row17928
