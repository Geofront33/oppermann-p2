import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedFamilyReplay

namespace OppermannP2.HalfJoint.RefinedRows.Row16840

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 16840

def geometry : Geometry := ⟨2222,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-16840-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-16840-fees.bin",14520

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 16904 picked price 2048 14520 = true :=
  refinedCheck% geometry,16904,picked,price,2048,14520

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 13752 (0,0) (279800701197,318845711138) :=
  refinedFeeScan% suffixInput, "joint-refined-16840-fees.bin",14520

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 105701556486 := by
  decide +kernel

theorem word_checked : markWord 16 (height 16904) price = 424579263461 :=
  (word_of_scan (Y:=height 16904) (f:=price) (result:=(279800701197,318845711138))
    (small:=105701556486) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185313390 := by
  decide +kernel

theorem margin :
    grossWord 445185313390 16904 (height 16904) -
      (424579263461 + squareWords 16840 16904 16 (height 16904) Grid.Q) = 2543993672 ∧
    424579263461 + squareWords 16840 16904 16 (height 16904) Grid.Q <
      grossWord 445185313390 16904 (height 16904) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 16840 16904 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^16840)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=16904) (picked:=picked) (price:=price)
    (roughWord:=445185313390) (marks:=424579263461) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row16840
namespace OppermannP2.HalfJoint.RefinedRows.Row16904

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 16904

def geometry : Geometry := ⟨2206,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-16904-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-16904-fees.bin",14584

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 16968 picked price 2048 14584 = true :=
  refinedCheck% geometry,16968,picked,price,2048,14584

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 13816 (0,0) (279962702063,318901432028) :=
  refinedFeeScan% suffixInput, "joint-refined-16904-fees.bin",14584

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 105761680466 := by
  decide +kernel

theorem word_checked : markWord 16 (height 16968) price = 424695126857 :=
  (word_of_scan (Y:=height 16968) (f:=price) (result:=(279962702063,318901432028))
    (small:=105761680466) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185314385 := by
  decide +kernel

theorem margin :
    grossWord 445185314385 16968 (height 16968) -
      (424695126857 + squareWords 16904 16968 16 (height 16968) Grid.Q) = 2497634096 ∧
    424695126857 + squareWords 16904 16968 16 (height 16968) Grid.Q <
      grossWord 445185314385 16968 (height 16968) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 16904 16968 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^16904)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=16968) (picked:=picked) (price:=price)
    (roughWord:=445185314385) (marks:=424695126857) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row16904
namespace OppermannP2.HalfJoint.RefinedRows.Row16968

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 16968

def geometry : Geometry := ⟨2190,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-16968-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-16968-fees.bin",14648

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 17032 picked price 2048 14648 = true :=
  refinedCheck% geometry,17032,picked,price,2048,14648

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 13880 (0,0) (280123878008,318955171642) :=
  refinedFeeScan% suffixInput, "joint-refined-16968-fees.bin",14648

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 105821373932 := by
  decide +kernel

theorem word_checked : markWord 16 (height 17032) price = 424808578367 :=
  (word_of_scan (Y:=height 17032) (f:=price) (result:=(280123878008,318955171642))
    (small:=105821373932) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185315286 := by
  decide +kernel

theorem margin :
    grossWord 445185315286 17032 (height 17032) -
      (424808578367 + squareWords 16968 17032 16 (height 17032) Grid.Q) = 2453153469 ∧
    424808578367 + squareWords 16968 17032 16 (height 17032) Grid.Q <
      grossWord 445185315286 17032 (height 17032) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 16968 17032 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^16968)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=17032) (picked:=picked) (price:=price)
    (roughWord:=445185315286) (marks:=424808578367) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row16968
namespace OppermannP2.HalfJoint.RefinedRows.Row17032

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 17032

def geometry : Geometry := ⟨2174,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-17032-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-17032-fees.bin",14712

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 17096 picked price 2048 14712 = true :=
  refinedCheck% geometry,17096,picked,price,2048,14712

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 13944 (0,0) (280284216600,319010565405) :=
  refinedFeeScan% suffixInput, "joint-refined-17032-fees.bin",14712

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 105880640051 := by
  decide +kernel

theorem word_checked : markWord 16 (height 17096) price = 424923256585 :=
  (word_of_scan (Y:=height 17096) (f:=price) (result:=(280284216600,319010565405))
    (small:=105880640051) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185316085 := by
  decide +kernel

theorem margin :
    grossWord 445185316085 17096 (height 17096) -
      (424923256585 + squareWords 17032 17096 16 (height 17096) Grid.Q) = 2406919296 ∧
    424923256585 + squareWords 17032 17096 16 (height 17096) Grid.Q <
      grossWord 445185316085 17096 (height 17096) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 17032 17096 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^17032)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=17096) (picked:=picked) (price:=price)
    (roughWord:=445185316085) (marks:=424923256585) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row17032
