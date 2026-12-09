import Fixed800ReplayJoin
import Payment800WordJoin
import SplitHardPanel0000To0512
import SplitWheelHardCertificate
import OppermannP2.Analytic.ReciprocalVerifiedCore

/-! The explicit archive supplies all fees and the old ordinary prefix.
Only the initialized widened mark state and the audited replay remain. -/

namespace OppermannP2.FiniteFeeChord.Zero800.Fixed

open LegendreP2 FiniteSieve SimdWords
open HalfTerminalFive (TentCountAt)
open HalfTerminalQuadratic
open OppermannP2.CoupledLattice.Packed.Extended

abbrev oldOrdinary := SplitHardBlock0112To0128.endpoint

set_option maxRecDepth 60000
set_option exponentiation.threshold 20000000
set_option maxHeartbeats 0

private theorem firstLower : baseAmount ≤ digit oldOrdinary.b 0 := by decide +kernel
private theorem nextLower : baseAmount ≤ digit oldOrdinary.b 1 := by decide +kernel

private theorem checkedEarly :
    HardReplay.scan 474 1190 HalfTerminalSharedWheel.Split.initialWords =
      some HalfTerminalSharedWheel.Split.hardWords := by
  rw [←splitWheelHardMatchesBank]
  exact SplitWheelHardThrough1664.covered

theorem count800_of_archive {n : ℕ} {seed result : State}
    (start : (2:ℕ)^524 ≤ n^2+2*n) (finish : n^2+2*n < (2:ℕ)^800)
    (initial : seedState reference lastLattice 0 (Rebased.liftPacked 17664 oldOrdinary)=some seed)
    (replay : auditedRun quoteAudit800 reference lastLattice 0 0 seed 4200=some result) :
    TentCountAt fixedCountDivisor n := by
  refine countOfAuditedReplay (old:=oldOrdinary) (tailBound:=tailPeak) start finish
    verified_joint_mass_edge initial ?_ firstLower nextLower tailWordWidth (by decide)
    (fun _ _ => tailPeakPaid ‹_›) (fun i _ => leftPaid i) (fun i _ => rightPaid i)
    (fun i _ => variationPaid i) replay
  intro A lower fit length d s cell
  exact Rebased.promoted_seed_sound (n:=n) (A:=A) (shift:=17664) fit length
    verified_joint_mass_edge checkedEarly SplitHardPanel0000To0512.through128 cell

#print axioms count800_of_archive

end OppermannP2.FiniteFeeChord.Zero800.Fixed
