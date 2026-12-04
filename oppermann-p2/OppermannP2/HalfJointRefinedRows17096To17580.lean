import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.HalfJointRefinedFamilyReplay

namespace OppermannP2.HalfJoint.RefinedRows.Row17096

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 17096

def geometry : Geometry := ⟨2158,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-17096-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-17096-fees.bin",14836

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 17220 picked price 2048 14836 = true :=
  refinedCheck% geometry,17220,picked,price,2048,14836

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 14068 (0,0) (280598779256,321418305108) :=
  refinedFeeScan% suffixInput, "joint-refined-17096-fees.bin",14836

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 105994658235 := by
  decide +kernel

theorem word_checked : markWord 16 (height 17220) price = 427445050442 :=
  (word_of_scan (Y:=height 17220) (f:=price) (result:=(280598779256,321418305108))
    (small:=105994658235) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185316803 := by
  decide +kernel

theorem margin :
    grossWord 445185316803 17220 (height 17220) -
      (427445050442 + squareWords 17096 17220 16 (height 17220) Grid.Q) = 16258406 ∧
    427445050442 + squareWords 17096 17220 16 (height 17220) Grid.Q <
      grossWord 445185316803 17220 (height 17220) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 17096 17220 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^17096)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=17220) (picked:=picked) (price:=price)
    (roughWord:=445185316803) (marks:=427445050442) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row17096
namespace OppermannP2.HalfJoint.RefinedRows.Row17220

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 17220

def geometry : Geometry := ⟨2127,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-17220-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-17220-fees.bin",14956

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 17340 picked price 2048 14956 = true :=
  refinedCheck% geometry,17340,picked,price,2048,14956

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 14188 (0,0) (280892892185,321300599826) :=
  refinedFeeScan% suffixInput, "joint-refined-17220-fees.bin",14956

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 106103051610 := by
  decide +kernel

theorem word_checked : markWord 16 (height 17340) price = 427435772168 :=
  (word_of_scan (Y:=height 17340) (f:=price) (result:=(280892892185,321300599826))
    (small:=106103051610) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185317996 := by
  decide +kernel

theorem margin :
    grossWord 445185317996 17340 (height 17340) -
      (427435772168 + squareWords 17220 17340 16 (height 17340) Grid.Q) = 150619039 ∧
    427435772168 + squareWords 17220 17340 16 (height 17340) Grid.Q <
      grossWord 445185317996 17340 (height 17340) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 17220 17340 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^17220)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=17340) (picked:=picked) (price:=price)
    (roughWord:=445185317996) (marks:=427435772168) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row17220
namespace OppermannP2.HalfJoint.RefinedRows.Row17340

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 17340

def geometry : Geometry := ⟨2097,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-17340-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-17340-fees.bin",15076

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 17460 picked price 2048 15076 = true :=
  refinedCheck% geometry,17460,picked,price,2048,15076

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 14308 (0,0) (281184413791,321378759739) :=
  refinedFeeScan% suffixInput, "joint-refined-17340-fees.bin",15076

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 106210030360 := by
  decide +kernel

theorem word_checked : markWord 16 (height 17460) price = 427620944167 :=
  (word_of_scan (Y:=height 17460) (f:=price) (result:=(281184413791,321378759739))
    (small:=106210030360) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185318931 := by
  decide +kernel

theorem margin :
    grossWord 445185318931 17460 (height 17460) -
      (427620944167 + squareWords 17340 17460 16 (height 17460) Grid.Q) = 88776089 ∧
    427620944167 + squareWords 17340 17460 16 (height 17460) Grid.Q <
      grossWord 445185318931 17460 (height 17460) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 17340 17460 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^17340)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=17460) (picked:=picked) (price:=price)
    (roughWord:=445185318931) (marks:=427620944167) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row17340
namespace OppermannP2.HalfJoint.RefinedRows.Row17460

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 17460

def geometry : Geometry := ⟨2067,by decide⟩

def picked : ℕ → ℕ := refinedPicks% "joint-refined-17460-stages.bin"

def quotes : Words := refinedFeeQuotes% "joint-refined-17460-fees.bin",15196

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

theorem checked : check geometry 17580 picked price 2048 15196 = true :=
  refinedCheck% geometry,17580,picked,price,2048,15196

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 14428 (0,0) (281472866622,321454113501) :=
  refinedFeeScan% suffixInput, "joint-refined-17460-fees.bin",15196

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 106315589030 := by
  decide +kernel

theorem word_checked : markWord 16 (height 17580) price = 427801889584 :=
  (word_of_scan (Y:=height 17580) (f:=price) (result:=(281472866622,321454113501))
    (small:=106315589030) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = 445185319696 := by
  decide +kernel

theorem margin :
    grossWord 445185319696 17580 (height 17580) -
      (427801889584 + squareWords 17460 17580 16 (height 17580) Grid.Q) = 29443090 ∧
    427801889584 + squareWords 17460 17580 16 (height 17580) Grid.Q <
      grossWord 445185319696 17580 (height 17580) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 17460 17580 n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^17460)) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:=17580) (picked:=picked) (price:=price)
    (roughWord:=445185319696) (marks:=427801889584) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end OppermannP2.HalfJoint.RefinedRows.Row17460
