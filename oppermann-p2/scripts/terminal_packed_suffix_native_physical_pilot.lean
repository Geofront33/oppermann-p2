import TerminalPackedPilot.FrozenSuffixStages
import TerminalPackedPilot.SuffixPhysicalChain
import OppermannP2.HalfTerminalQuadraticPackedSuffixCaps
import OppermannP2.HalfTerminalQuadraticGapPhysicalBatch

/-! Join the first native checkpoints to the physical proof via checked upper bounds. -/

namespace OppermannPackedStagePilot

open Finset OppermannP2 OppermannP2.HalfTerminalQuadratic LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.MarkBuckets (bucket)
open LegendreP2.Joint.Packed (view)
open LegendreP2.FiniteSieve.SimdWords (mix mix_get)

set_option Elab.async false
set_option maxRecDepth 35000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

theorem stage3_envelopes : (third.suffix 6635).checkCovers 10389 gapSample3=true := by
  decide +kernel

private noncomputable def initialNative : PackedChain.Cursor := ⟨gapSample3,1606,662,false⟩
private def nativeGroups (j : ℕ) : Group := if j=3 then gapSampleGroup4 else gapSampleGroup5
private def nativeSaved (j : ℕ) : PackedStage := if j=4 then gapSample4 else gapSample5
private noncomputable def markedAt1606 : Finset ℕ :=
  (bucket 1600 1602∪bucket 1602 1604)∪bucket 1604 1606

noncomputable def markedAt1610 : Finset ℕ := (markedAt1606∪GapSchedule.block 3)∪GapSchedule.block 4

def nativeCursor1610 : PackedChain.Cursor := ⟨gapSample5,1610,666,false⟩

private theorem initialPrimeSet : ((5793:ℕ).primesBelow)∪markedAt1606=GapSchedule.priorAt 3 := by
  change ((5793:ℕ).primesBelow)∪markedAt1606=Greaves.First.prior 1606
  unfold markedAt1606
  rw [←Finset.union_assoc,←Finset.union_assoc,←HardReplay.cutoff_eq,
    Greaves.First.prior_union (by decide : 1600 ≤ 1602),Greaves.First.prior_union (by decide : 1602 ≤ 1604),
    Greaves.First.prior_union (by decide : 1604 ≤ 1606)]

theorem primeSetAt1610 : ((5793:ℕ).primesBelow)∪markedAt1610=GapSchedule.priorAt 5 := by
  unfold markedAt1610
  rw [←Finset.union_assoc,←Finset.union_assoc,initialPrimeSet,GapSchedule.priorAt_union,GapSchedule.priorAt_union]

theorem markedAt1610_excludes_base {p : ℕ} (inMarked : p ∈ markedAt1610) :
    p ∉ GapSchedule.priorAt 0 := by
  intro base
  have exclude {j : ℕ} (member : p ∈ GapSchedule.block j) : False :=
    (Finset.disjoint_left.mp (GapSchedule.priorAt_disjoint j))
      ((GapSchedule.priorAt_mono (Nat.zero_le j)) base) member
  change p ∈ (((GapSchedule.block 0∪GapSchedule.block 1)∪GapSchedule.block 2)∪
    GapSchedule.block 3)∪GapSchedule.block 4 at inMarked
  simp only [Finset.mem_union] at inMarked
  rcases inMarked with (((s0 | s1) | s2) | s3) | s4
  all_goals exact exclude (by assumption)

theorem markedAt1610_eq : markedAt1610=GapSchedule.markedAt 5 := by
  ext p
  have union_eq := primeSetAt1610
  rw [←GapSchedule.priorAt_zero] at union_eq
  have membership : p ∈ GapSchedule.priorAt 0 ∨ p ∈ markedAt1610 ↔
      p ∈ GapSchedule.priorAt 5 := by
    simpa only [Finset.mem_union] using
      Iff.of_eq (congrArg (fun set : Finset ℕ => p ∈ set) union_eq)
  rw [GapSchedule.markedAt,Finset.mem_sdiff]
  exact ⟨fun hp => ⟨membership.mp (Or.inr hp),markedAt1610_excludes_base hp⟩,
    fun hp => (membership.mpr hp.1).resolve_left hp.2⟩

theorem weightsAt1610 {p : ℕ} (inMarked : p ∈ markedAt1610) :
    0 ≤ GapSchedule.weight p ∧ GapSchedule.weight p ≤ (666:ℕ) := by
  have member : p ∈ GapSchedule.priorAt 5 := by
    rw [←primeSetAt1610]
    exact Finset.mem_union_right _ inMarked
  have excluded := markedAt1610_excludes_base inMarked
  have out := GapSchedule.weight_in_prior (by decide : 5 ≤ 4303) member excluded
  exact out

private theorem weighs0 {p : ℕ} (hp : p ∈ bucket 1600 1602) : GapSchedule.weight p=658 := by
  have proof := GapSchedule.weight_on_block (i:=0) (by decide) hp
  rw [GapSchedule.group_score (by decide : 0 < 4303)] at proof
  exact proof

private theorem weighs1 {p : ℕ} (hp : p ∈ bucket 1602 1604) : GapSchedule.weight p=660 := by
  have proof := GapSchedule.weight_on_block (i:=1) (by decide) hp
  rw [GapSchedule.group_score (by decide : 1 < 4303)] at proof
  exact proof

private theorem weighs2 {p : ℕ} (hp : p ∈ bucket 1604 1606) : GapSchedule.weight p=662 := by
  have proof := GapSchedule.weight_on_block (i:=2) (by decide) hp
  rw [GapSchedule.group_score (by decide : 2 < 4303)] at proof
  exact proof

private theorem nativeEdges :
    PackedChain.Suffix.Checked 6635 10388 (mix 10389 coordinate 0) (suffixPair 6635 base)
      initialNative (GapSchedule.frozenEntriesFrom nativeGroups nativeSaved 3 2) :=
  ⟨gapSample4_from_native,gapSample5_checked,trivial⟩

theorem native_physical_through1610 {n A lo hi : ℕ}
    (large : 2^60 ≤ n) (fit : lo ≤ 33536) (band : InFiniteScore lo hi n) :
    PackedChain.Suffix.SoundTrace 6635
      (GapSchedule.modelAt n A lo ((5793:ℕ).primesBelow) HardReplay.cachedPages.table)
      initialNative markedAt1606 (GapSchedule.frozenEntriesFrom nativeGroups nativeSaved 3 2) := by
  have trusted := (linked_suffix_physical (A:=A) large fit band
    (fun _ hp => weighs0 hp) (fun _ hp => weighs1 hp) (fun _ hp => weighs2 hp)).2.2.1
  have capped (p : ℕ) (member : p ∈ markedAt1606) :
      0 ≤ GapSchedule.weight p ∧ GapSchedule.weight p ≤ (662:ℕ) := by
    unfold markedAt1606 at member
    rcases Finset.mem_union.mp member with earlier | mp
    · rcases Finset.mem_union.mp earlier with mp | mp
      · rw [weighs0 mp]; norm_num
      · rw [weighs1 mp]; norm_num
    · rw [weighs2 mp]; norm_num
  have baseBound {d s} (cell : TerminalCell lo ((5793:ℕ).primesBelow) d s) :
      HalfJoint.hardMass Grid.Q n A d ((5793:ℕ).primesBelow) ≤ HardReplay.cachedPages.table.pos s :=
    (HardReplay.cached_hard HardReplay.pages_checked large fit band cell).1
  have initial := PackedStage.checkCovers_sound (offset:=6635) (half:=10388) (by decide) trusted capped (@baseBound)
    stage3_envelopes
  have primes : ∀ p ∈ ((5793:ℕ).primesBelow)∪markedAt1606,p.Prime := by
    rw [initialPrimeSet]
    exact fun _ h => (Nat.mem_primesBelow.mp h).2
  have accepted (j : ℕ) (first : 3 ≤ j) (last : j < 3+2) :
      checkGroup terminalHigh (GapSchedule.group j) (nativeGroups j)=true := by
    interval_cases j
    · exact gapSampleGroup4_checked
    · exact gapSampleGroup5_checked
  have inputs := GapSchedule.inputs_of_frozen_range (n:=n) (A:=A) (lower:=lo)
    (start:=3) (count:=2) (hard:=HardReplay.cachedPages.table) (old:=initialNative)
    (saved:=nativeSaved) (cache:=nativeGroups)
    (by decide) initialPrimeSet (by decide) (by decide) accepted
  have coords (i : ℕ) (live : i ≤ 10388) : view (mix 10389 coordinate 0) i=i := by
    unfold view
    rw [mix_get,ite_eq_left (show i < 10389 by omega)]
    exact coordinates i (by omega)
  exact PackedChain.Suffix.sound_of_checked (offset:=6635) (half:=10388)
    (by decide) (by decide) coords (suffixPair_agrees base_agrees)
    (@baseBound) initial primes capped inputs nativeEdges

theorem native_at1610 {n A lo hi : ℕ} (large : 2^60 ≤ n) (fit : lo ≤ 33536)
    (band : InFiniteScore lo hi n) :
    PackedChain.Suffix.SoundAt 6635
      (GapSchedule.modelAt n A lo ((5793:ℕ).primesBelow) HardReplay.cachedPages.table)
      nativeCursor1610 markedAt1610 :=
  (native_physical_through1610 large fit band).2.2.1

#print axioms stage3_envelopes
#print axioms markedAt1610_eq
#print axioms native_physical_through1610
#print axioms native_at1610

end OppermannPackedStagePilot
