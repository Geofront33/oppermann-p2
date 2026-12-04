import OppermannP2.Analytic.ButheBitmapPsiBatch
import OppermannP2.Analytic.ButheBitmapPsiPilot

/-! An adaptive batch that crosses two proper-prime-power jumps. -/

namespace OppermannP2.ButheTransfer

open Real Chebyshev LegendreP2.CompletePrimes
open private basis basis_checked from OppermannP2.Analytic.ButheWidePsiPilot

set_option Elab.async false
set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private abbrev origin : ℕ := 12073
private abbrev width : ℕ := 928
private abbrev stop : ℕ := origin + width

open Lean Elab Term in
elab "bitmapBatchPrimeWords%" : term =>
  pure (LegendreP2.ProofNumeral.encode (segmentPrimeMask origin width basis) 256)

private def primeWords : ℕ := bitmapBatchPrimeWords%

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
elab "bitmapBatchPowerWords%" : term =>
  pure (LegendreP2.ProofNumeral.encode (powerMask origin width primeWords basis) 256)

private def powerWords : ℕ := bitmapBatchPowerWords%

private theorem powerWords_checked : powerMask origin width primeWords basis = powerWords := by
  decide +kernel

private theorem powerWords_correct : CorrectPowerMask origin width powerWords := by
  rw [← powerWords_checked, ← primeWords_checked]
  exact segmentPowerMask_earlyBand (by decide) (by decide +kernel) (by decide) basis_checked

open Lean Elab Term in
elab "bitmapBatchCandidate%" : term => do
  let some (rows, state) :=
      proposeBitmapPsiRows origin width primeWords powerWords stop 128 128 bitmapPsiPilotState
    | throwError "Adaptive ψ batch candidate failed"
  let codes := rows.map fun row => match row with
    | .ordinary p => p
    | .proper => 0
  return toExpr (codes, (state.site, state.low, state.high))

private def proposal : List ℕ × ℕ × ℕ × ℕ := bitmapBatchCandidate%

private def rows : List BitmapPsiRow := proposal.1.map fun p =>
  if p = 0 then .proper else .ordinary p

/-- The carry produced for 13001 by the adaptive-bucket candidate. -/
def bitmapPsiBatchPilotState : GapPsiState := ⟨proposal.2.1, proposal.2.2.1, proposal.2.2.2⟩

private theorem batch_checked :
    replayBitmapPsiRows origin width primeWords powerWords rows bitmapPsiPilotState =
      some bitmapPsiBatchPilotState := by
  decide +kernel

/-- The adaptive pilot extends the already checked prefix from site 12073. -/
theorem bitmapPsiBatchPilotVerified : VerifiedGapPsi bitmapPsiBatchPilotState :=
  replayBitmapPsiRows_sound primeWords_correct powerWords_correct (by decide +kernel)
    bitmapPsiPilotVerified batch_checked

private def properRows (site : ℕ) : List BitmapPsiRow → List ℕ
  | [] => []
  | .ordinary p :: tail => properRows p tail
  | .proper :: tail => (site + 1) :: properRows (site + 1) tail

/-- Both proper powers, 23 cubed and 113 squared, required singleton handling. -/
theorem bitmapPsiBatchPilot_proper_rows : properRows origin rows = [12167, 12769] := by
  decide +kernel

/-- The checked real band through 13000, ending just before the carry 13001. -/
theorem psiBand_direct_13000 : PsiBand 13000 0.81 := by
  intro x hx top
  have endSite : bitmapPsiBatchPilotState.site = 13001 := by decide +kernel
  exact bitmapPsiBatchPilotVerified.2 x hx (top.trans_lt (by norm_num [endSite]))

end OppermannP2.ButheTransfer
