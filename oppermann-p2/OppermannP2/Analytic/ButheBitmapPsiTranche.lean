import OppermannP2.Analytic.ButheBitmapPsiBatchPilot

/-! The next adaptive ψ tranche, checked without storing its generated row list. -/

namespace OppermannP2.ButheTransfer

open Real Chebyshev LegendreP2.CompletePrimes
open private basis basis_checked from OppermannP2.Analytic.ButheWidePsiPilot

/-- The executable proposal can be checked by recording only the final carry.
The soundness theorems supply the hidden row list and its verified coverage. -/
theorem verifyBitmapPsiProposal {origin width prime power finish maxLength fuel : ℕ}
    {s fin : GapPsiState} (pr : ∀ i ≤ width, prime.testBit i = true ↔ (origin + i).Prime)
    (pp : CorrectPowerMask origin width power) (pos : 1 ≤ s.site) (old : VerifiedGapPsi s)
    (out : (proposeBitmapPsiRows origin width prime power finish maxLength fuel s).map Prod.snd =
      some fin) : VerifiedGapPsi fin ∧ fin.site = finish := by
  obtain ⟨⟨rows, carry⟩, found, same⟩ := Option.map_eq_some_iff.mp out
  change carry = fin at same
  subst carry
  obtain ⟨accepted, terminal⟩ := proposeBitmapPsiRows_checked found
  exact ⟨replayBitmapPsiRows_sound pr pp pos old accepted, terminal⟩

set_option Elab.async false
set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private abbrev origin : ℕ := 13001
private abbrev width : ℕ := 19770
private abbrev stop : ℕ := origin + width

open Lean Elab Term in
elab "psiTranchePrimeWords%" : term =>
  pure (LegendreP2.ProofNumeral.encode (segmentPrimeMask origin width basis) 1024)

private def primeWords : ℕ := psiTranchePrimeWords%

private theorem primeWords_checked : segmentPrimeMask origin width basis = primeWords := by
  decide +kernel

private theorem primeWords_correct : ∀ i ≤ width, primeWords.testBit i = true ↔ (origin + i).Prime := by
  rw [← primeWords_checked]
  apply segmentPrimeMask_spec (by decide) (by decide +kernel)
  intro p hp
  have tiny : p < 223607 := hp.trans_lt (by decide +kernel)
  have full : p < limit := tiny.trans (by decide)
  rw [← basis_checked]
  simpa only [Nat.testBit_mod_two_pow, tiny, decide_true, Bool.true_and] using bits_spec full

open Lean Elab Term in
elab "psiTranchePowerWords%" : term =>
  pure (LegendreP2.ProofNumeral.encode (powerMask origin width primeWords basis) 1024)

private def powerWords : ℕ := psiTranchePowerWords%

private theorem powerWords_checked : powerMask origin width primeWords basis = powerWords := by
  decide +kernel

private theorem powerWords_correct : CorrectPowerMask origin width powerWords := by
  rw [← powerWords_checked, ← primeWords_checked]
  exact segmentPowerMask_earlyBand (by decide) (by decide +kernel) (by decide) basis_checked

private def proposal : Option (List BitmapPsiRow × GapPsiState) :=
  proposeBitmapPsiRows origin width primeWords powerWords stop 256 1024 bitmapPsiBatchPilotState

private def proposalSummary : Option (GapPsiState × ℕ × ℕ) :=
  proposal.map fun (rows, state) => (state, rows.length, rows.count .proper)

open Lean Elab Term in
elab "psiTrancheSummary%" : term => do
  let some (carry, rows, proper) := proposalSummary
    | throwError "The adaptive ψ tranche could not reach its endpoint"
  return toExpr (carry.site, carry.low, carry.high, rows, proper)

private def summary : ℕ × ℕ × ℕ × ℕ × ℕ := psiTrancheSummary%

/-- The exact ψ carry at the end of the 19,770-site tranche. -/
def bitmapPsiTrancheState : GapPsiState := ⟨summary.1, summary.2.1, summary.2.2.1⟩

private theorem proposalSummary_checked :
    proposalSummary = some (bitmapPsiTrancheState, summary.2.2.2.1, summary.2.2.2.2) := by
  decide +kernel

private theorem tranche_checked : VerifiedGapPsi bitmapPsiTrancheState ∧ bitmapPsiTrancheState.site = stop := by
  apply verifyBitmapPsiProposal primeWords_correct powerWords_correct (by decide +kernel)
    bitmapPsiBatchPilotVerified
  have h := congrArg (Option.map Prod.fst) proposalSummary_checked
  simpa only [proposalSummary, proposal, Option.map_map, Function.comp_def, Option.map_some] using h

/-- The established prefix reaches all real arguments strictly below 32771. -/
theorem bitmapPsiTrancheVerified : VerifiedGapPsi bitmapPsiTrancheState := tranche_checked.1

/-- Absolute square-root error through 32768. -/
theorem psiBand_direct_32768 : PsiBand 32768 0.81 := by
  intro x hx hi
  exact bitmapPsiTrancheVerified.2 x hx (hi.trans_lt (by norm_num [tranche_checked.2]))

/-- The same certificate also gives the prefix through 20000. -/
theorem psiBand_direct_20000 : PsiBand 20000 0.81 := by
  intro x hx hi
  exact psiBand_direct_32768 x hx (hi.trans (by norm_num))

end OppermannP2.ButheTransfer
