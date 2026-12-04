import OppermannP2.Analytic.ButheSparsePsiBlocks
import OppermannP2.Analytic.ButheSegmentPsiStage22A

/-! Kernel checks for a sequence of sparse ψ blocks. A proposal may shrink a
block until its mixed endpoint inequalities are both accepted. -/

namespace OppermannP2.ButheTransfer

open Chebyshev Real
open OppermannP2.CompactThetaCount (compactBasis compactBasis_checked compactMask_correct)
open LegendreP2.CompletePrimes (bits_spec limit)

private def acceptSparseBlock (origin width prime proper k : ℕ) (s : GapPsiState) :
    Option GapPsiState :=
  let t := sparsePsiBlockNext origin prime proper k s
  if 1 ≤ s.site ∧ origin ≤ s.site ∧ t.site ≤ origin+width ∧ t.site.log2 ≤ 36 ∧
      WidePsiBucketBudget s t
    then some t
    else none

private theorem acceptSparseBlock_sound {origin width prime proper k : ℕ} {s t : GapPsiState}
    (pr : ∀ i ≤ width, prime.testBit i = true ↔ (origin+i).Prime)
    (pw : CorrectProperPowerMask origin width proper) (old : VerifiedGapPsi s)
    (checked : acceptSparseBlock origin width prime proper k s = some t) : VerifiedGapPsi t := by
  unfold acceptSparseBlock at checked
  dsimp only at checked
  split at checked
  · rename_i h
    rw [← Option.some.inj checked]
    exact extendVerified_sparsePsiBlock h.1 h.2.1 h.2.2.1 h.2.2.2.1 pr pw old h.2.2.2.2
  · contradiction

def replaySparsePsi (origin width prime proper : ℕ) : List ℕ → GapPsiState → Option GapPsiState
  | [], s => some s
  | k :: rest, s => (acceptSparseBlock origin width prime proper k s).bind
      (replaySparsePsi origin width prime proper rest)

theorem replaySparsePsi_sound {origin width prime proper : ℕ} {ks : List ℕ} {s t : GapPsiState}
    (pr : ∀ i ≤ width, prime.testBit i = true ↔ (origin+i).Prime)
    (pw : CorrectProperPowerMask origin width proper) (old : VerifiedGapPsi s)
    (checked : replaySparsePsi origin width prime proper ks s = some t) : VerifiedGapPsi t := by
  induction ks generalizing s with
  | nil =>
    have h := Option.some.inj checked
    exact h ▸ old
  | cons k ks ih =>
    cases step : acceptSparseBlock origin width prime proper k s with
    | none => simp [replaySparsePsi, step] at checked
    | some mid =>
      have rest : replaySparsePsi origin width prime proper ks mid = some t := by
        simpa [replaySparsePsi, step] using checked
      exact ih (acceptSparseBlock_sound pr pw old step) rest

private def findSparseBlock (origin width prime proper : ℕ) (s : GapPsiState) :
    ℕ → Option (ℕ × GapPsiState)
  | 0 => (acceptSparseBlock origin width prime proper 0 s).map fun t => (0,t)
  | k+1 =>
    if s.site+8*2^(k+1) ≤ origin+width then
      match acceptSparseBlock origin width prime proper (k+1) s with
      | some t => some (k+1,t)
      | none => findSparseBlock origin width prime proper s k
    else findSparseBlock origin width prime proper s k

private def proposeSparseTile (origin width prime proper maxDepth : ℕ) (s : GapPsiState) :
    Option (List ℕ × GapPsiState) :=
  let rec run (s : GapPsiState) (passed : List ℕ) : ℕ → Option (List ℕ × GapPsiState)
    | 0 => if s.site = origin+width then some (passed.reverse,s) else none
    | remaining+1 =>
      if s.site = origin+width then some (passed.reverse,s)
      else match findSparseBlock origin width prime proper s maxDepth with
        | none => none
        | some (k,t) => run t (k::passed) remaining
  run s [] (width/8+1)

private theorem compactProper_correct {origin width : ℕ} (top : origin+width < 16385^2) :
    CorrectProperPowerMask origin width (sitesMask (properPowerSites origin width compactBasis)) := by
  apply properPowerSites_mask_correct
  intro p hp
  have fit : p < 16385 := hp.trans_lt (Nat.sqrt_lt'.mpr top)
  rw [← compactBasis_checked]
  simpa only [Nat.testBit_mod_two_pow, fit, decide_true, Bool.true_and]
    using bits_spec (fit.trans_le (by decide : 16385 ≤ limit))

open Lean Elab Term in
elab "sparseTilePrime%" origin:num "," width:num : term =>
  pure (LegendreP2.ProofNumeral.encode (segmentPrimeMask origin.getNat width.getNat compactBasis) 1024)

open Lean Elab Term in
elab "sparseTileProper%" origin:num "," width:num : term =>
  pure (LegendreP2.ProofNumeral.encode
    (sitesMask (properPowerSites origin.getNat width.getNat compactBasis)) 1024)

open Lean Elab Command Term in
elab "checkedSparsePsiTile" current:ident " after " prev:ident " from " before:ident
    " at " origin:num " width " width:num " depth " maxDepth:num : command => do
  let started ← IO.monoMsNow
  let prime := mkIdentFrom current (current.getId.appendAfter "_prime")
  let proper := mkIdentFrom current (current.getId.appendAfter "_proper")
  let plan := mkIdentFrom current (current.getId.appendAfter "_plan")
  let valid := mkIdentFrom current (current.getId.appendAfter "_valid")
  elabCommand (← `(private def $prime : ℕ := sparseTilePrime% $origin, $width))
  elabCommand (← `(private def $proper : ℕ := sparseTileProper% $origin, $width))
  let (blocks, t) ← liftTermElabM do
    let p ← unsafe Term.evalTerm ℕ (mkConst ``Nat) prime
    let q ← unsafe Term.evalTerm ℕ (mkConst ``Nat) proper
    let s ← unsafe Term.evalTerm GapPsiState (mkConst ``GapPsiState) prev
    if s.site != origin.getNat then
      throwError "Sparse ψ tile starts at {origin.getNat}, but the input carry is at {s.site}"
    let some t := proposeSparseTile origin.getNat width.getNat p q maxDepth.getNat s
      | throwError "No accepted subdivision of the sparse ψ tile at {origin.getNat}"
    pure t
  let blockTerm := quote blocks
  let point := Syntax.mkNumLit (toString t.site)
  let lo := Syntax.mkNumLit (toString t.low)
  let hi := Syntax.mkNumLit (toString t.high)
  elabCommand (← `(private def $plan : List ℕ := $blockTerm))
  elabCommand (← `(def $current : GapPsiState := ⟨$point, $lo, $hi⟩))
  elabCommand (← `(theorem $valid : VerifiedGapPsi $current := by
    have maskPrime : segmentPrimeMask $origin $width compactBasis = $prime := by decide +kernel
    have maskProper : sitesMask (properPowerSites $origin $width compactBasis) = $proper := by
      decide +kernel
    have pr : ∀ i ≤ $width, ($prime).testBit i = true ↔ ($origin+i).Prime := by
      rw [← maskPrime]
      exact compactMask_correct (by decide) (by decide +kernel) (by decide)
    have pw : CorrectProperPowerMask $origin $width $proper := by
      rw [← maskProper]
      exact compactProper_correct (by decide)
    exact replaySparsePsi_sound pr pw $before
      (show replaySparsePsi $origin $width $prime $proper $plan $prev = some $current from by
        decide +kernel)))
  let elapsed := (← IO.monoMsNow) - started
  logInfo m!"checked sparse psi tile {origin.getNat}–{t.site}, width {width.getNat}, {blocks.length} blocks, {elapsed} ms"

#print axioms replaySparsePsi_sound

end OppermannP2.ButheTransfer
