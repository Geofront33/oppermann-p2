import TerminalPackedPilot.FrozenSuffixStages
import TerminalPackedPilot.PhysicalThird
import OppermannP2.HalfTerminalQuadraticGapPhysicalBatch
import OppermannP2.HalfTerminalQuadraticGapMovingReplay
import OppermannP2.HalfTerminalQuadraticPackedSuffixCaps

/-! The seed for the moving replay keeps both head and tail observations. -/

namespace OppermannPackedStagePilot

open Finset OppermannP2 OppermannP2.HalfTerminalQuadratic LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.MarkBuckets (bucket)

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

def movingSample3 : PackedStage := gapSuffixSampleAt% 3 14856

theorem movingSample3_envelopes :
    (third.suffix (phaseFloor 1606)).checkCovers 14856 movingSample3=true := by
  decide +kernel

private theorem blockWeight0 {p : ℕ} (member : p ∈ bucket 1600 1602) : GapSchedule.weight p=658 := by
  have value := GapSchedule.weight_on_block (i:=0) (by decide) member
  rw [GapSchedule.group_score (by decide : 0 < 4303)] at value
  exact value

private theorem blockWeight1 {p : ℕ} (member : p ∈ bucket 1602 1604) : GapSchedule.weight p=660 := by
  have value := GapSchedule.weight_on_block (i:=1) (by decide) member
  rw [GapSchedule.group_score (by decide : 1 < 4303)] at value
  exact value

private theorem blockWeight2 {p : ℕ} (member : p ∈ bucket 1604 1606) : GapSchedule.weight p=662 := by
  have value := GapSchedule.weight_on_block (i:=2) (by decide) member
  rw [GapSchedule.group_score (by decide : 2 < 4303)] at value
  exact value

private theorem markedAt3_eq : (bucket 1600 1602∪bucket 1602 1604)∪bucket 1604 1606=GapSchedule.markedAt 3 := by
  apply GapSchedule.eq_markedAt
  · change GapSchedule.priorAt 0∪((GapSchedule.block 0∪GapSchedule.block 1)∪GapSchedule.block 2)=_
    rw [←union_assoc,←union_assoc,GapSchedule.priorAt_union,GapSchedule.priorAt_union,GapSchedule.priorAt_union]
  · intro p member base
    have excludes {j : ℕ} (entered : p ∈ GapSchedule.block j) : False :=
      disjoint_left.mp (GapSchedule.priorAt_disjoint j)
        (GapSchedule.priorAt_mono (Nat.zero_le j) base) entered
    change p∈(GapSchedule.block 0∪GapSchedule.block 1)∪GapSchedule.block 2 at member
    simp only [mem_union] at member
    rcases member with (first | second) | third
    all_goals exact excludes (by assumption)

theorem moving_native_at1606 {n A lo hi : ℕ}
    (large : 2^60 ≤ n) (fit : lo ≤ 33536) (band : InFiniteScore lo hi n) :
    PackedChain.Suffix.SoundAt (phaseFloor 1606)
      (GapSchedule.modelAt n A lo (GapSchedule.priorAt 0) HardReplay.cachedPages.table)
      ⟨movingSample3,1606,662,false⟩ (GapSchedule.markedAt 3) := by
  have baseBound {d s : ℕ} (cell : TerminalCell lo (GapSchedule.priorAt 0) d s) :
      HalfJoint.hardMass Grid.Q n A d (GapSchedule.priorAt 0) ≤ HardReplay.cachedPages.table.pos s := by
    rw [GapSchedule.priorAt_zero] at cell ⊢
    exact (HardReplay.cached_hard HardReplay.pages_checked large fit band cell).1
  have weights (p : ℕ) (member : p ∈ GapSchedule.markedAt 3) :
      0 ≤ GapSchedule.weight p ∧ GapSchedule.weight p ≤ (662:ℕ) :=
    GapSchedule.weight_in_prior (by decide : 3 ≤ 4303)
      (mem_sdiff.mp member).1 (mem_sdiff.mp member).2
  have seed := third_physical (n:=n) (A:=A) large fit band
    (fun _ member => blockWeight0 member) (fun _ member => blockWeight1 member)
    (fun _ member => blockWeight2 member)
  rw [markedAt3_eq,←GapSchedule.priorAt_zero] at seed
  have suffix := PackedStage.suffix_sound_of_lattice (offset:=phaseFloor 1606) seed weights (@baseBound)
  exact PackedStage.checkCovers_sound (offset:=phaseFloor 1606) (half:=14855)
    (by decide) suffix weights (@baseBound) movingSample3_envelopes

#print axioms movingSample3_envelopes
#print axioms moving_native_at1606

end OppermannPackedStagePilot
