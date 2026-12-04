import OppermannP2.Analytic.CompactThetaPilot

/-! Materialize and check one carry per shared sieve tile. An archived
carry can be used to resume without reducing all earlier tiles again. -/

namespace OppermannP2.CompactThetaCount

open Chebyshev OppermannP2.ButheTransfer

/-- The left endpoint is the start of the newly certified compact range. -/
def VerifiedPrefix (s : Carry) : Prop :=
  s.Correct ∧ ∀ x : ℝ, (10000019 : ℝ) ≤ x → x < s.point → |theta x-x| ≤ x/1024

theorem pilotThrough : VerifiedPrefix pilotBatchEnd := by
  simpa only [VerifiedPrefix, pilotBatch_point, Nat.cast_ofNat] using pilotBatchVerified

theorem extendVerifiedPrefix {origin width mask : ℕ} {blocks : List ℕ} {s t : Carry}
    (before : VerifiedPrefix s)
    (maskOK : ∀ i ≤ width, mask.testBit i = true ↔ (origin+i).Prime)
    (check : replay origin width mask blocks s = some t) : VerifiedPrefix t := by
  have done := replay_sound maskOK before.1 check
  refine ⟨done.2.1, ?_⟩
  intro x hx stop
  rcases lt_or_ge x (s.point : ℝ) with early | late
  · exact before.2 x hx early
  · exact done.2.2 x late stop

open Lean Elab Term in
elab "compactTileMask%" origin:num "," width:num : term =>
  pure (LegendreP2.ProofNumeral.encode (segmentPrimeMask origin.getNat width.getNat compactBasis) 2048)

open Lean Elab Term in
elab "compactTileCarry%" origin:num "," width:num "," mask:term "," blocks:term "," prev:term : term => do
  let bitmap ← unsafe Term.evalTerm ℕ (mkConst ``Nat) mask
  let tile ← unsafe Term.evalTerm (List ℕ) (mkApp (mkConst ``List [.zero]) (mkConst ``Nat)) blocks
  let start ← unsafe Term.evalTerm Carry (mkConst ``Carry) prev
  let some next := replay origin.getNat width.getNat bitmap tile start
    | throwError "Compact quartic tile at {origin.getNat} failed the relative-error replay"
  return mkApp3 (mkConst ``Carry.mk) (toExpr next.point) (toExpr next.low) (toExpr next.high)

open Lean Elab Command in
/-- Each tile builds the basis sieve once, checks the slices and two real
endpoint budgets, and records the exact outgoing carry. -/
elab "checkedCompactThetaChunk" current:ident " after " previous:ident " from " previousOK:ident
    " at " origin:num " width " width:num " using " blocks:term : command => do
  let mask := mkIdentFrom current (current.getId.appendAfter "_mask")
  let correct := mkIdentFrom current (current.getId.appendAfter "_valid")
  elabCommand (← `(private def $mask : ℕ := compactTileMask% $origin, $width))
  elabCommand (← `(def $current : Carry := compactTileCarry% $origin, $width, $mask, $blocks, $previous))
  elabCommand (← `(theorem $correct : VerifiedPrefix $current := by
    have mask_checked : segmentPrimeMask $origin $width compactBasis = $mask := by decide +kernel
    have maskOK : ∀ i ≤ $width, ($mask).testBit i = true ↔ ($origin+i).Prime := by
      rw [← mask_checked]
      exact compactMask_correct (by decide) (by decide +kernel) (by decide)
    exact extendVerifiedPrefix $previousOK maskOK
      (show replay $origin $width $mask $blocks $previous = some $current from by decide +kernel)))

#print axioms extendVerifiedPrefix

end OppermannP2.CompactThetaCount
