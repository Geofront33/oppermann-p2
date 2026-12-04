import OppermannP2.Analytic.ButheBitmapPsiStage22
import OppermannP2.Analytic.ButheWidePsiPilot
import Batteries.Tactic.OpenPrivate

/-! Continue the directly checked ψ band using a square-root segmented sieve. -/

namespace OppermannP2.ButheTransfer

open Chebyshev Real Lean Elab Term
open private basis basis_checked from OppermannP2.Analytic.ButheWidePsiPilot

set_option Elab.async false
set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private abbrev origin : ℕ := 4194305
private abbrev width : ℕ := 1060

elab "segmentPsiStage22Mask%" : term =>
  pure (LegendreP2.ProofNumeral.encode (powerMask origin width (segmentPrimeMask origin width basis) basis) 1024)

private def mask : ℕ := segmentPsiStage22Mask%

private theorem mask_checked : powerMask origin width (segmentPrimeMask origin width basis) basis = mask := by
  decide +kernel

elab "segmentPsiStage22Sites%" : term => do
  let mut sites : Array ℕ := #[]
  for i in [1:width+1] do
    if mask.testBit i then sites := sites.push (origin+i)
  return toExpr sites.toList

private def sites : List ℕ := segmentPsiStage22Sites%

elab "segmentPsiStage22Carry%" : term => do
  let some state := replayWidePsiGaps true origin width mask sites bitmapPsiStage22State
    | throwError "First segmented ψ replay did not accept its endpoint tests"
  return mkApp3 (mkConst ``GapPsiState.mk) (toExpr state.site) (toExpr state.low) (toExpr state.high)

def segmentPsiStage22AState : GapPsiState := segmentPsiStage22Carry%

private theorem replay_checked :
    replayWidePsiGaps true origin width mask sites bitmapPsiStage22State = some segmentPsiStage22AState := by
  decide +kernel

theorem segmentPsiStage22AVerified : VerifiedGapPsi segmentPsiStage22AState :=
  extendVerifiedWidePsi_earlyBand (by decide) (by decide +kernel) (by decide) basis_checked
    mask_checked (by decide +kernel) bitmapPsiStage22Verified replay_checked

/-- A checked extension of the absolute error estimate at the first analytic seam. -/
theorem psiBand_direct_4195328 : PsiBand 4195328 0.81 := by
  intro x hx hi
  exact segmentPsiStage22AVerified.2 x hx (hi.trans_lt (by norm_num [segmentPsiStage22AState]))

#print axioms psiBand_direct_4195328

end OppermannP2.ButheTransfer
