import OppermannP2.Analytic.ButheBitmapPsiTranche

/-! Packed adaptive stages from the checked square-root prime basis. -/

namespace OppermannP2.ButheTransfer

open LegendreP2.CompletePrimes
open private basis basis_checked from OppermannP2.Analytic.ButheWidePsiPilot

/-- The inclusive prime slice obtained from the checked square-root basis. -/
def stagePrimeSlice (lo hi : ℕ) : ℕ := segmentPrimeMask lo (hi - lo) basis

/-- Set the proper prime-power positions in the same slice. -/
def stagePowerSlice (lo hi : ℕ) : ℕ :=
  powerMask lo (hi - lo) (stagePrimeSlice lo hi) basis

private theorem stageBasis_spec {lo hi : ℕ} (order : lo ≤ hi) (bound : hi ≤ 5 * 10^10) :
    ∀ p ≤ (lo + (hi - lo)).sqrt, basis.testBit p = true ↔ p.Prime := by
  intro p hp
  rw [Nat.add_sub_of_le order] at hp
  have ceiling : hi.sqrt < 223607 := Nat.sqrt_lt'.mpr (bound.trans_lt (by decide))
  have small := hp.trans_lt ceiling
  have stop := small.trans (by decide : 223607 < limit)
  rw [← basis_checked]
  simpa only [Nat.testBit_mod_two_pow, small, decide_true, Bool.true_and] using bits_spec stop

/-- The executable checkpoint includes the carry and both row counts. -/
def summarizePsiBatch (origin width prime power finish maxLength fuel : ℕ)
    (s : GapPsiState) : Option (GapPsiState × ℕ × ℕ) :=
  (proposeBitmapPsiRows origin width prime power finish maxLength fuel s).map fun (rows, fin) =>
    (fin, rows.length, rows.count .proper)

/-- Candidate output for a stage, using the exact sieve and no supplied row list. -/
def summarizePsiStage (lo hi maxLength fuel : ℕ) (s : GapPsiState) :
    Option (GapPsiState × ℕ × ℕ) :=
  summarizePsiBatch lo (hi - lo) (stagePrimeSlice lo hi) (stagePowerSlice lo hi)
    hi maxLength fuel s

private def packStageRows (site : ℕ) : List BitmapPsiRow → ℕ
  | [] => 0
  | .proper :: rest => packStageRows (site + 1) rest <<< 10
  | .ordinary p :: rest => (p - site) ||| (packStageRows p rest <<< 10)

/-- A packed natural encodes ordinary endpoint differences and zero for a
proper singleton. Decoding is independent of the generator and subsequent checks. -/
def unpackStageRows (site : ℕ) : ℕ → ℕ → List BitmapPsiRow
  | 0, _ => []
  | n + 1, word =>
    let gap := word % 1024
    if gap = 0 then .proper :: unpackStageRows (site + 1) n (word >>> 10)
    else .ordinary (site + gap) :: unpackStageRows (site + gap) n (word >>> 10)

/-- Validate only the retained rows, leaving rejected generator trials outside
the kernel. The packed word has no additional leading entries. -/
def checkPackedPsiStage (lo hi prime power rows proper word : ℕ)
    (s : GapPsiState) : Option GapPsiState :=
  let unpacked := unpackStageRows s.site rows word
  if unpacked.count .proper = proper ∧ word >>> (10 * rows) = 0 then
    replayBitmapPsiRows lo (hi - lo) prime power unpacked s
  else none

private theorem validatePsiStage {lo hi prime power rows proper word : ℕ}
    {s fin : GapPsiState} (order : lo ≤ hi) (begin : 2 ≤ lo)
    (separate : (lo + (hi - lo)).sqrt < lo) (bound : hi ≤ 5 * 10^10)
    (pc : stagePrimeSlice lo hi = prime)
    (pwc : powerMask lo (hi - lo) prime basis = power)
    (pos : 1 ≤ s.site) (old : VerifiedGapPsi s)
    (checked : checkPackedPsiStage lo hi prime power rows proper word s = some fin) :
    VerifiedGapPsi fin := by
  have basisOK := stageBasis_spec order bound
  have pr : ∀ i ≤ hi - lo, prime.testBit i = true ↔ (lo + i).Prime := by
    rw [← pc]
    exact segmentPrimeMask_spec begin separate basisOK
  have pp : CorrectPowerMask lo (hi - lo) power := by
    rw [← pwc]
    exact correctPowerMask_of_primeViews pr basisOK
  simp only [checkPackedPsiStage] at checked
  split at checked
  · exact replayBitmapPsiRows_sound pr pp pos old checked
  · contradiction

open Lean Elab Term in
elab "stagePsiPrime%" lo:num hi:num : term =>
  pure (LegendreP2.ProofNumeral.encode (stagePrimeSlice lo.getNat hi.getNat) 4096)

open Lean Elab Term in
elab "stagePsiPower%" lo:num hi:num : term =>
  pure (LegendreP2.ProofNumeral.encode (stagePowerSlice lo.getNat hi.getNat) 4096)

open Lean Elab Term in
elab "stagePsiRows%" lo:num hi:num size:num fuel:num seedLow:num seedHigh:num : term => do
  let start : GapPsiState := ⟨lo.getNat, seedLow.getNat, seedHigh.getNat⟩
  let some (rows, _) := proposeBitmapPsiRows lo.getNat (hi.getNat - lo.getNat)
      (stagePrimeSlice lo.getNat hi.getNat) (stagePowerSlice lo.getNat hi.getNat)
      hi.getNat size.getNat fuel.getNat start
    | throwError "The ψ stage candidate did not reach the right endpoint"
  return LegendreP2.ProofNumeral.encode (packStageRows lo.getNat rows) 4096

/- The bitmaps and accepted rows are literal candidates independently checked in the kernel. -/
open Lean Elab Command in
elab "checkedPsiStage" state:ident verified:ident " after " start:ident previous:ident
    lo:num hi:num size:num fuel:num seedLow:num seedHigh:num
    low:num high:num rows:num proper:num : command => do
  let primes := mkIdentFrom state (state.getId.appendAfter "_primes")
  let powers := mkIdentFrom state (state.getId.appendAfter "_powers")
  let packed := mkIdentFrom state (state.getId.appendAfter "_packed")
  let summary := mkIdentFrom state (state.getId.appendAfter "_summary_checked")
  elabCommand (← `(private def $primes : ℕ := stagePsiPrime% $lo $hi))
  elabCommand (← `(private def $powers : ℕ := stagePsiPower% $lo $hi))
  elabCommand (← `(private def $packed : ℕ := stagePsiRows% $lo $hi $size $fuel $seedLow $seedHigh))
  elabCommand (← `(def $state : GapPsiState := ⟨$hi, $low, $high⟩))
  elabCommand (← `(private theorem $summary :
    checkPackedPsiStage $lo $hi $primes $powers $rows $proper $packed $start =
      some $state := by decide +kernel))
  elabCommand (← `(theorem $verified : VerifiedGapPsi $state := by
    exact validatePsiStage (by decide) (by decide) (by decide +kernel) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) $previous $summary))

end OppermannP2.ButheTransfer
