import TerminalPackedPilot.MovingNativeSeed

/-! Compute two moving checkpoints and use the common physical batch lemma.
The kernel recomputes each transition when checking the proposed literal. -/

namespace OppermannPackedStagePilot

open OppermannP2 OppermannP2.HalfTerminalQuadratic LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.FiniteSieve.SimdWords (mix)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

private def croppedSample3 : PackedStage := gapSlice% movingSample3 1
private theorem cropSample3 : movingSample3.suffix 1=croppedSample3 := by rfl

checkPackedPilot% movingSample4 computedStage4
  (croppedSample3.stepSuffixPruned 2169 14854 (mix 14855 coordinate 0)
    (suffixPair 2169 base) gapSampleGroup4 false 1606 662)

private def croppedSample4 : PackedStage := gapSlice% movingSample4 1
private theorem cropSample4 : movingSample4.suffix 1=croppedSample4 := by rfl

checkPackedPilot% movingSample5 computedStage5
  (croppedSample4.stepSuffixPruned 2170 14853 (mix 14854 coordinate 0)
    (suffixPair 2170 base) gapSampleGroup5 false 1608 664)

def movingGroups (j : ℕ) : Group := if j=3 then gapSampleGroup4 else gapSampleGroup5

noncomputable def movingSnapshots (j : ℕ) : PackedStage :=
  if j=4 then movingSample4 else if j=5 then movingSample5 else movingSample3

theorem movingStage4 :
    (movingSample3.suffix 1).stepSuffixPruned 2169 14854 (mix 14855 coordinate 0)
      (suffixPair 2169 base) gapSampleGroup4 false 1606 662=some movingSample4 := by
  rw [cropSample3]
  exact computedStage4

theorem movingStage5 :
    (movingSample4.suffix 1).stepSuffixPruned 2170 14853 (mix 14854 coordinate 0)
      (suffixPair 2170 base) gapSampleGroup5 false 1608 664=some movingSample5 := by
  rw [cropSample4]
  exact computedStage5

theorem moving_native_at1610 {n A lo hi : ℕ}
    (large : 2^60 ≤ n) (fit : lo ≤ 33536) (band : InFiniteScore lo hi n) :
    PackedChain.Suffix.SoundAt (phaseFloor 1610)
      (GapSchedule.modelAt n A lo (GapSchedule.priorAt 0) HardReplay.cachedPages.table)
      (GapSchedule.cursorAt movingSnapshots 5) (GapSchedule.markedAt 5) := by
  have baseBound {d s : ℕ} (cell : TerminalCell lo (GapSchedule.priorAt 0) d s) :
      HalfJoint.hardMass Grid.Q n A d (GapSchedule.priorAt 0) ≤ HardReplay.cachedPages.table.pos s := by
    rw [GapSchedule.priorAt_zero] at cell ⊢
    exact (HardReplay.cached_hard HardReplay.pages_checked large fit band cell).1
  have groups (j : ℕ) (first : 3 ≤ j) (last : j < 3+2) :
      checkGroup terminalHigh (GapSchedule.group j) (movingGroups j)=true := by
    interval_cases j
    · exact gapSampleGroup4_checked
    · exact gapSampleGroup5_checked
  have checked : PackedChain.Moving.Checked phaseFloor coordinate base (GapSchedule.cursorAt movingSnapshots 3)
      (GapSchedule.frozenEntriesFrom movingGroups movingSnapshots 3 2) :=
    ⟨⟨by decide,movingStage4⟩,⟨by decide,movingStage5⟩,trivial⟩
  exact GapSchedule.physical_after_moving_batch (start:=3) (count:=2) coordinates base_agrees
    (@baseBound) (by decide) (moving_native_at1606 large fit band) groups checked

#print axioms movingStage4
#print axioms movingStage5
#print axioms moving_native_at1610

end OppermannPackedStagePilot
