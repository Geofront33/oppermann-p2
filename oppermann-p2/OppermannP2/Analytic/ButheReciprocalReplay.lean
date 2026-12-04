import OppermannP2.Analytic.ButheReciprocalLedger
import OppermannP2.Analytic.CompactThetaBatch

/-! Exact integer replay of the reciprocal-prime ledger against shared prime bitmaps. -/

namespace OppermannP2.ButheTransfer.ReciprocalBins

open OppermannP2.CompactThetaCount (compactBasis compactMask_correct)
open OppermannP2.ExplicitChebyshevButhe (logDen)

def checkBin (origin tileWidth mask : ℕ) (budget : ℤ) (s : Carry) (box : ℕ×ℕ) : Option Carry :=
  let offset := s.point+1-origin
  let endpoint := s.point+box.1
  if origin ≤ s.point+1 ∧ offset+box.1 ≤ tileWidth+1 ∧ box.1 ≤ 8*2^box.2 ∧
      LogAdmissible s.point ∧ LogAdmissible endpoint then
    let counts := bitmapSliceStats mask offset box.1 box.2
    let t := s.advance endpoint (lowerWord logDen (s.point+1) counts.1 counts.2)
      (upperWord logDen (s.point+1) box.1 counts.1 counts.2)
    if t.hi-(logLogWords s.point).1-t.minimum ≤ budget then some t else none
  else none

theorem checkBin_sound {origin tileWidth mask base : ℕ} {budget : ℤ} {s t : Carry} {box : ℕ×ℕ}
    (start : 2 ≤ base) (primes : ∀ i ≤ tileWidth, mask.testBit i=true ↔ (origin+i).Prime)
    (old : s.Correct base budget) (check : checkBin origin tileWidth mask budget s box = some t) :
    t.Correct base budget := by
  let offset := s.point+1-origin
  let endpoint := s.point+box.1
  let stats := bitmapSliceStats mask offset box.1 box.2
  let lower := lowerWord logDen (s.point+1) stats.1 stats.2
  let upper := upperWord logDen (s.point+1) box.1 stats.1 stats.2
  let expected := s.advance endpoint lower upper
  change (if origin ≤ s.point+1 ∧ offset+box.1 ≤ tileWidth+1 ∧ box.1 ≤ 8*2^box.2 ∧
    LogAdmissible s.point ∧ LogAdmissible endpoint then
      if expected.hi-(logLogWords s.point).1-expected.minimum ≤ budget then some expected else none
    else none) = some t at check
  split at check <;> try contradiction
  rename_i valid
  split at check <;> try contradiction
  rename_i safe
  rw [←Option.some.inj check]
  obtain ⟨originFit,span,pad,logLeft,logRight⟩ := valid
  have translate : origin+offset=s.point+1 := by unfold offset; omega
  have realTranslate : (origin:ℝ)+offset=(s.point:ℝ)+1 := by exact_mod_cast translate
  have bounds := reciprocal_slice (origin:=origin) (Q:=logDen) (depth:=box.2)
    (by omega : 0 < origin+offset) primes span pad
  dsimp only at bounds
  rw [translate,realTranslate,consecutive_mass] at bounds
  exact Carry.advance_sound start (Nat.le_add_right ..) old logLeft logRight bounds safe

def replay (origin tileWidth mask : ℕ) (budget : ℤ) : List (ℕ×ℕ) → Carry → Option Carry
  | [],s => some s
  | box::boxes,s => (checkBin origin tileWidth mask budget s box).bind (replay origin tileWidth mask budget boxes)

theorem replay_sound {origin tileWidth mask base : ℕ} {budget : ℤ} {boxes : List (ℕ×ℕ)} {s t : Carry}
    (start : 2 ≤ base) (primes : ∀ i ≤ tileWidth, mask.testBit i=true ↔ (origin+i).Prime)
    (old : s.Correct base budget) (check : replay origin tileWidth mask budget boxes s=some t) : t.Correct base budget := by
  induction boxes generalizing s with
  | nil =>
    simp only [replay,Option.some.injEq] at check
    subst t
    exact old
  | cons box boxes ih =>
    unfold replay at check
    cases step : checkBin origin tileWidth mask budget s box with
    | none => simp [step] at check
    | some next => exact ih (checkBin_sound start primes old step) (by simpa [step] using check)

open Lean Elab Term in
elab "reciprocalTileCarry%" origin:num "," tileWidth:num "," mask:term "," budget:num "," boxes:term "," prior:term : term => do
  let bitmap ← unsafe Term.evalTerm ℕ (mkConst ``Nat) mask
  let intervals ← unsafe Term.evalTerm (List (ℕ×ℕ)) (toTypeExpr (List (ℕ×ℕ))) boxes
  let st ← unsafe Term.evalTerm Carry (mkConst ``Carry) prior
  let some st' := replay origin.getNat tileWidth.getNat bitmap budget.getNat intervals st
    | throwError "Reciprocal prime ledger failed at {origin.getNat}"
  return mkAppN (mkConst ``Carry.mk) #[toExpr st'.point,toExpr st'.lo,toExpr st'.hi,toExpr st'.minimum,
    toExpr st'.lateLower,toExpr st'.lateUpper]

open Lean Elab Command in
elab "checkedReciprocalTile" next:ident " after " previous:ident " from " sound:ident
    " at " origin:num " width " tileWidth:num "," base:num "," budget:num " using " boxes:term : command => do
  let mask := mkIdentFrom next (next.getId.appendAfter "_mask")
  let valid := mkIdentFrom next (next.getId.appendAfter "_valid")
  elabCommand (← `(private def $mask : ℕ := compactTileMask% $origin, $tileWidth))
  elabCommand (← `(def $next : Carry := reciprocalTileCarry% $origin, $tileWidth, $mask, $budget, $boxes, $previous))
  elabCommand (← `(theorem $valid : Carry.Correct $base $budget $next := by
    have correct : segmentPrimeMask $origin $tileWidth compactBasis = $mask := by decide +kernel
    have allPrimes : ∀ i ≤ $tileWidth, ($mask).testBit i=true ↔ ($origin+i).Prime := by
      rw [←correct]
      exact compactMask_correct (by decide) (by decide +kernel) (by decide)
    exact replay_sound (by decide) allPrimes $sound
      (show replay $origin $tileWidth $mask $budget $boxes $previous=some $next from by decide +kernel)))

#print axioms replay_sound

end OppermannP2.ButheTransfer.ReciprocalBins
