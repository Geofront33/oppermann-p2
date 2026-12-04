import QuadraticMovingReplay.Batch6To12
import QuadraticMovingReplay.Batch13To31

namespace OppermannPackedStagePilot

open OppermannP2 OppermannP2.HalfTerminalQuadratic LegendreP2 LegendreP2.FiniteSieve

set_option Elab.async false
set_option maxRecDepth 40000

private theorem packedHard {n A lo hi : ℕ}
    (large : 2^60 ≤ n) (fit : lo ≤ 33536) (band : InFiniteScore lo hi n) {d s : ℕ}
    (cell : TerminalCell lo (GapSchedule.priorAt 0) d s) :
    HalfJoint.hardMass Grid.Q n A d (GapSchedule.priorAt 0) ≤ HardReplay.cachedPages.table.pos s := by
  rw [GapSchedule.priorAt_zero] at cell ⊢
  exact (HardReplay.cached_hard HardReplay.pages_checked large fit band cell).1

theorem moving_physical_at1624 {n A lo hi : ℕ}
    (large : 2^60 ≤ n) (fit : lo ≤ 33536) (band : InFiniteScore lo hi n) :
    PackedChain.Suffix.SoundAt (phaseFloor 1624)
      (GapSchedule.modelAt n A lo (GapSchedule.priorAt 0) HardReplay.cachedPages.table)
      (GapSchedule.cursorAt QuadraticMovingReplay.Batch6To12.snapshots 12) (GapSchedule.markedAt 12) :=
  QuadraticMovingReplay.Batch6To12.physical_endpoint _ base_agrees (@packedHard n A lo hi large fit band)
    (moving_native_at1610 large fit band)

theorem moving_physical_at1662 {n A lo hi : ℕ}
    (large : 2^60 ≤ n) (fit : lo ≤ 33536) (band : InFiniteScore lo hi n) :
    PackedChain.Suffix.SoundAt (phaseFloor 1662)
      (GapSchedule.modelAt n A lo (GapSchedule.priorAt 0) HardReplay.cachedPages.table)
      (GapSchedule.cursorAt QuadraticMovingReplay.Batch13To31.snapshots 31) (GapSchedule.markedAt 31) :=
  QuadraticMovingReplay.Batch13To31.physical_endpoint _ base_agrees (@packedHard n A lo hi large fit band)
    (moving_physical_at1624 large fit band)

#print axioms moving_physical_at1624
#print axioms moving_physical_at1662

end OppermannPackedStagePilot
