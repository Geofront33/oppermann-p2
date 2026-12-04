import OppermannP2.Analytic.ExplicitChebyshevButheChunk
import OppermannP2.InitialCertificate.FrontierThirdProduct

namespace OppermannP2.ExplicitChebyshevButhe

open LegendreP2.CompletePrimes OppermannP2.InitialCertificate.SegmentPrimes
open private rightBitmap_spec from OppermannP2.InitialCertificate.FrontierSegmentProduct
open private thirdBitmap_spec thirdOrigin from OppermannP2.InitialCertificate.FrontierThirdProduct

set_option Elab.async false
set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Concatenate the already certified bitmaps for the first three sieve segments. -/
private def joinedBitmap : ℕ :=
  (bits % 2 ^ limit) ||| ((rightBitmap % 2 ^ limit) <<< limit) |||
    ((thirdBitmap % 2 ^ limit) <<< (2 * limit))

private theorem bitmap_spec {n : ℕ} (hn : n < 3 * limit) :
    joinedBitmap.testBit n = true ↔ n.Prime := by
  simp only [joinedBitmap, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
  by_cases first : n < limit
  · have shift1 : ¬ limit ≤ n := Nat.not_le_of_lt first
    have shift2 : ¬ 2 * limit ≤ n := by omega
    simpa only [first, shift1, shift2, decide_true, decide_false, Bool.true_and,
      Bool.false_and, Bool.or_false] using bits_spec first
  by_cases second : n < 2 * limit
  · have shift1 : limit ≤ n := Nat.le_of_not_gt first
    have shift2 : ¬ 2 * limit ≤ n := Nat.not_le_of_lt second
    have valid1 : n - limit < limit := by omega
    have spec := rightBitmap_spec valid1
    rw [Nat.add_sub_of_le shift1] at spec
    simpa only [first, shift1, valid1, shift2, decide_true, decide_false, Bool.true_and,
      Bool.false_and, Bool.false_or, Bool.or_false] using spec
  · have shift1 : limit ≤ n := by omega
    have shift2 : 2 * limit ≤ n := Nat.le_of_not_gt second
    have invalid1 : ¬ n - limit < limit := by omega
    have valid2 : n - 2 * limit < limit := by omega
    have spec := thirdBitmap_spec valid2
    rw [show thirdOrigin = 2 * limit from rfl, Nat.add_sub_of_le shift2] at spec
    simpa only [first, shift1, shift2, invalid1, valid2, decide_true, decide_false, Bool.true_and,
      Bool.false_and, Bool.false_or] using spec

/-- Extract the inclusive local bitmask for a pair of prime endpoints. -/
def butheSlice (lo hi : ℕ) : ℕ := (joinedBitmap >>> lo) % 2 ^ (hi - lo + 1)

theorem butheSlice_spec {lo hi mask : ℕ} (end_in_range : hi < 3 * limit)
    (ordered : lo ≤ hi) (checked : butheSlice lo hi = mask) (i : ℕ) (h : i ≤ hi - lo) :
    mask.testBit i = true ↔ (lo + i).Prime := by
  have ht : lo + i < 3 * limit := by omega
  rw [← checked]
  simpa only [butheSlice, Nat.testBit_mod_two_pow, Nat.lt_succ_of_le h, decide_true,
    Bool.true_and, Nat.testBit_shiftRight] using bitmap_spec ht

private def packedRows (lo hi : ℕ) : ℕ := Id.run do
  let mask := butheSlice lo hi
  let mut prev := lo
  let mut rowCount := 0
  let mut packed := 0
  for i in [1:hi - lo + 1] do
    if mask.testBit i then
      let p := lo + i
      let bin := proposeGridBin (normalized p p.log2)
      let row := (p - prev) + 256 * bin
      packed := packed ||| (row <<< (20 * rowCount))
      rowCount := rowCount + 1
      prev := p
  return packed

open Lean Elab Term in
elab "butheMask%" lo:num hi:num : term =>
  pure (LegendreP2.ProofNumeral.encode (butheSlice lo.getNat hi.getNat) 4096)

open Lean Elab Term in
elab "butheRows%" lo:num hi:num : term =>
  pure (LegendreP2.ProofNumeral.encode (packedRows lo.getNat hi.getNat) 4096)

/- A chunk line records its endpoints, row count, and two exact final numerators. -/
open Lean Elab Command in
elab "checkedButheChunk" current:ident " after " previous:ident
    lo:num hi:num count:num low:num high:num : command => do
  let mask := mkIdentFrom current (current.getId.appendAfter "_mask")
  let packed := mkIdentFrom current (current.getId.appendAfter "_packed")
  elabCommand (← `(private def $mask : ℕ := butheMask% $lo $hi))
  elabCommand (← `(private def $packed : ℕ := butheRows% $lo $hi))
  elabCommand (← `(theorem $current : VerifiedThrough ⟨$hi, $low, $high⟩ := by
    have mask_ok : butheSlice $lo $hi = $mask := by decide +kernel
    refine extend_verified (rows := $count) (packed := $packed)
      (butheSlice_spec (by decide) (by decide) mask_ok) (by decide)
      $previous ?_
    decide +kernel))

end OppermannP2.ExplicitChebyshevButhe
