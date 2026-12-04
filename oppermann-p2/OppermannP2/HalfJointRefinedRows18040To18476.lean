import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedFamilyReplay

namespace OppermannP2.HalfJoint.RefinedRows.Row18040

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18040

def geometry : Geometry := ⟨1922,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-18040-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-18040-fees.bin",15768

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 18152 picked price 2048 15768 = true :=
  refinedCheck% geometry,18152,picked,price,2048,15768

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 15000 (0,0) (282804575192,321496455051) :=
  refinedFeeScan% suffixInput, "joint-refined-18040-fees.bin",15768

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 106799900758 := by
  decide +kernel

theorem word_checked : markWord 16 (height 18152) price = 428328695146 :=
  (word_of_scan (Y:=height 18152) (f:=price) (result:=(282804575192,321496455051))
    (small:=106799900758) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185321839 := by
  decide +kernel

theorem margin :
    grossWord 445185321839 18152 (height 18152) -
      (428328695146 + squareWords 18040 18152 16 (height 18152) Grid.Q) = 59806215 ∧
    428328695146 + squareWords 18040 18152 16 (height 18152) Grid.Q <
      grossWord 445185321839 18152 (height 18152) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 18040 18152 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^18040)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=18152) (picked:=picked) (price:=price)
    (roughWord:=445185321839) (marks:=428328695146) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row18040
namespace OppermannP2.HalfJoint.RefinedRows.Row18152

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18152

def geometry : Geometry := ⟨1894,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-18152-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-18152-fees.bin",15876

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 18260 picked price 2048 15876 = true :=
  refinedCheck% geometry,18260,picked,price,2048,15876

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 15108 (0,0) (283047959914,321422042389) :=
  refinedFeeScan% suffixInput, "joint-refined-18152-fees.bin",15876

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 106887973521 := by
  decide +kernel

theorem word_checked : markWord 16 (height 18260) price = 428342383079 :=
  (word_of_scan (Y:=height 18260) (f:=price) (result:=(283047959914,321422042389))
    (small:=106887973521) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185322051 := by
  decide +kernel

theorem margin :
    grossWord 445185322051 18260 (height 18260) -
      (428342383079 + squareWords 18152 18260 16 (height 18260) Grid.Q) = 147326733 ∧
    428342383079 + squareWords 18152 18260 16 (height 18260) Grid.Q <
      grossWord 445185322051 18260 (height 18260) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 18152 18260 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^18152)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=18260) (picked:=picked) (price:=price)
    (roughWord:=445185322051) (marks:=428342383079) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row18152
namespace OppermannP2.HalfJoint.RefinedRows.Row18260

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18260

def geometry : Geometry := ⟨1867,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-18260-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-18260-fees.bin",15984

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 18368 picked price 2048 15984 = true :=
  refinedCheck% geometry,18368,picked,price,2048,15984

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 15216 (0,0) (283288976485,321491013162) :=
  refinedFeeScan% suffixInput, "joint-refined-18260-fees.bin",15984

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 106975024873 := by
  decide +kernel

theorem word_checked : markWord 16 (height 18368) price = 428498432765 :=
  (word_of_scan (Y:=height 18368) (f:=price) (result:=(283288976485,321491013162))
    (small:=106975024873) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185322226 := by
  decide +kernel

theorem margin :
    grossWord 445185322226 18368 (height 18368) -
      (428498432765 + squareWords 18260 18368 16 (height 18368) Grid.Q) = 91273117 ∧
    428498432765 + squareWords 18260 18368 16 (height 18368) Grid.Q <
      grossWord 445185322226 18368 (height 18368) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 18260 18368 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^18260)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=18368) (picked:=picked) (price:=price)
    (roughWord:=445185322226) (marks:=428498432765) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row18260
namespace OppermannP2.HalfJoint.RefinedRows.Row18368

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18368

def geometry : Geometry := ⟨1840,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-18368-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-18368-fees.bin",16092

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 18476 picked price 2048 16092 = true :=
  refinedCheck% geometry,18476,picked,price,2048,16092

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 15324 (0,0) (283527465026,321563062866) :=
  refinedFeeScan% suffixInput, "joint-refined-18368-fees.bin",16092

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 107061061219 := by
  decide +kernel

theorem word_checked : markWord 16 (height 18476) price = 428656546086 :=
  (word_of_scan (Y:=height 18476) (f:=price) (result:=(283527465026,321563062866))
    (small:=107061061219) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185322369 := by
  decide +kernel

theorem margin :
    grossWord 445185322369 18476 (height 18476) -
      (428656546086 + squareWords 18368 18476 16 (height 18476) Grid.Q) = 31965147 ∧
    428656546086 + squareWords 18368 18476 16 (height 18476) Grid.Q <
      grossWord 445185322369 18476 (height 18476) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 18368 18476 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^18368)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=18476) (picked:=picked) (price:=price)
    (roughWord:=445185322369) (marks:=428656546086) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row18368
