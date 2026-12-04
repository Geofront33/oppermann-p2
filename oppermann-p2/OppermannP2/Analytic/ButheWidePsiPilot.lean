import OppermannP2.Analytic.ButheWidePsiReplay
import OppermannP2.Analytic.ButhePsiGapPilot

/-! A wide-word extension of the initial ψ band using a genuine segmented sieve. -/

namespace OppermannP2.ButheTransfer

open Chebyshev Real LegendreP2.CompletePrimes

set_option Elab.async false
set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private abbrev origin : ℕ := 10007
private abbrev width : ℕ := 2000
private abbrev bucketEnd : ℕ := 10079
private abbrev stop : ℕ := origin + width

open Lean Elab Term in
elab "widePilotBasis%" : term =>
  pure (LegendreP2.ProofNumeral.encode (bits % 2 ^ 223607) 1024)

private def basis : ℕ := widePilotBasis%

private theorem basis_checked : bits % 2 ^ 223607 = basis := by decide +kernel

open Lean Elab Term in
elab "widePilotSegment%" : term =>
  pure (LegendreP2.ProofNumeral.encode
    (powerMask origin width (segmentPrimeMask origin width basis) basis) 1024)

private def mask : ℕ := widePilotSegment%

private theorem mask_checked :
    powerMask origin width (segmentPrimeMask origin width basis) basis = mask := by decide +kernel

private theorem mask_correct : CorrectPowerMask origin width mask := by
  rw [← mask_checked]
  exact segmentPowerMask_earlyBand (by decide) (by decide +kernel) (by decide) basis_checked

open Lean Elab Term in
elab "widePilotSites%" first:num last:num : term => do
  let mut sites : Array ℕ := #[]
  for n in [first.getNat + 1:last.getNat + 1] do
    if mask.testBit (n - origin) then
      sites := sites.push n
  return toExpr sites.toList

private def bucketSites : List ℕ := widePilotSites% 10007 10079
private def gapSites : List ℕ := widePilotSites% 10079 12007

open Lean Elab Term in
elab "widePilotBucketCarry%" : term => do
  let some state := replayWidePsiGaps false origin width mask bucketSites psiGapPilotState
    | throwError "Wide ψ bucket candidate failed"
  return mkApp3 (mkConst ``GapPsiState.mk) (toExpr state.site) (toExpr state.low) (toExpr state.high)

private def bucketCarry : GapPsiState := widePilotBucketCarry%

private theorem bucket_replayed :
    replayWidePsiGaps false origin width mask bucketSites psiGapPilotState = some bucketCarry := by
  decide +kernel

private theorem bucket_verified : VerifiedGapPsi bucketCarry :=
  extendVerifiedWidePsi_bucket mask_correct (by decide) psiGapPilotVerified bucket_replayed
    (by decide +kernel)

open Lean Elab Term in
elab "widePilotCarry%" : term => do
  let some state := replayWidePsiGaps true origin width mask gapSites bucketCarry
    | throwError "Wide ψ gap candidate failed"
  return mkApp3 (mkConst ``GapPsiState.mk) (toExpr state.site) (toExpr state.low) (toExpr state.high)

/-- The exact carry at the first prime after the extended interval. -/
def widePsiPilotState : GapPsiState := widePilotCarry%

private theorem gaps_replayed :
    replayWidePsiGaps true origin width mask gapSites bucketCarry = some widePsiPilotState := by
  decide +kernel

/-- The pilot verifies 213 additional prime-power jumps across one 2,000-site
segment. The first seven use a single mixed-sign bucket. -/
theorem widePsiPilotVerified : VerifiedGapPsi widePsiPilotState :=
  extendVerifiedWidePsi_earlyBand (by decide) (by decide +kernel) (by decide) basis_checked
    mask_checked (by decide +kernel) bucket_verified gaps_replayed

theorem widePsiPilot_row_counts : bucketSites.length = 7 ∧ gapSites.length = 206 := by
  decide +kernel

/-- Absolute square-root error through 12,000. The replay itself covers all
real arguments below the terminal prime 12,007. -/
theorem psiBand_direct_12000 : PsiBand 12000 0.81 := by
  intro x hx hi
  have terminal : (12000 : ℝ) < widePsiPilotState.site := by
    have : widePsiPilotState.site = 12007 := by decide +kernel
    norm_num [this]
  exact widePsiPilotVerified.2 x hx (hi.trans_lt terminal)

end OppermannP2.ButheTransfer
