import TerminalPackedPilot.NativeSuffixPhysical
import QuadraticSuffixReplay.Batch6To17
import QuadraticSuffixReplay.Batch18To49

/-! Compose checked batches by their canonical endpoint states. -/

namespace OppermannPackedStagePilot

open OppermannP2 OppermannP2.HalfTerminalQuadratic LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (view)
open LegendreP2.FiniteSieve.SimdWords (mix mix_get)

set_option Elab.async false
set_option maxRecDepth 40000

private theorem packedCoordinates (i : ℕ) (live : i ≤ 10388) :
    view (mix 10389 coordinate 0) i=i := by
  unfold view
  rw [mix_get,ite_eq_left (show i < 10389 by omega)]
  exact coordinates i (by omega)

private theorem packedHard {n A lo hi : ℕ}
    (large : 2^60 ≤ n) (fit : lo ≤ 33536) (band : InFiniteScore lo hi n)
    {d s : ℕ}
    (cell : TerminalCell lo (GapSchedule.priorAt 0) d s) :
    HalfJoint.hardMass Grid.Q n A d (GapSchedule.priorAt 0) ≤ HardReplay.cachedPages.table.pos s := by
  rw [GapSchedule.priorAt_zero] at cell ⊢
  exact (HardReplay.cached_hard HardReplay.pages_checked large fit band cell).1

theorem native_physical_at1698 {n A lo hi : ℕ}
    (large : 2^60 ≤ n) (fit : lo ≤ 33536) (band : InFiniteScore lo hi n) :
    PackedChain.Suffix.SoundAt 6635
      (GapSchedule.modelAt n A lo (GapSchedule.priorAt 0) HardReplay.cachedPages.table)
      (GapSchedule.cursorAt QuadraticSuffixReplay.Batch18To49.snapshots 49) (GapSchedule.markedAt 49) := by
  have initial : PackedChain.Suffix.SoundAt 6635
      (GapSchedule.modelAt n A lo (GapSchedule.priorAt 0) HardReplay.cachedPages.table)
      (GapSchedule.cursorAt QuadraticSuffixReplay.Batch6To17.snapshots 5) (GapSchedule.markedAt 5) := by
    rw [GapSchedule.priorAt_zero,←markedAt1610_eq]
    exact native_at1610 large fit band
  have baseRead := suffixPair_agrees (offset:=6635) (half:=10388) base_agrees
  have established := QuadraticSuffixReplay.Batch6To17.physical_endpoint packedCoordinates
    baseRead (@packedHard n A lo hi large fit band) initial
  exact QuadraticSuffixReplay.Batch18To49.physical_endpoint packedCoordinates
    baseRead (@packedHard n A lo hi large fit band) established

#print axioms native_physical_at1698

end OppermannPackedStagePilot
