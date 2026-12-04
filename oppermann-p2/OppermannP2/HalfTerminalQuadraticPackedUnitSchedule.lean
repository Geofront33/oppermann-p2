import OppermannP2.HalfTerminalQuadraticPackedUnitStage
import OppermannP2.HalfTerminalQuadraticCompressedSchedule

/-! Attach checked packed receipts to the already certified compressed prime schedule. -/

namespace OppermannP2.HalfTerminalQuadratic.PackedUnitSchedule

open Finset LegendreP2 LegendreP2.FiniteSieve HalfJoint
open PackedUnitPrograms (Context)
open PackedUnitStage (ColumnChecked exactStep physical_stage)
open PackedUnitTruncation.MarkHigher1601 (unitRead)
open CompressedSchedule
open private enters_before from OppermannP2.HalfTerminalQuadraticCompressedSchedule

set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0
noncomputable section

structure StageParametersFrom (ctx : Context) (previous j : ℕ) : Prop where
  checked : checkGroup terminalHigh (CompressedSchedule.group j) ctx.group=true
  previousLevel : ctx.level=level previous
  previousWeight : ctx.previousWeight=level previous-944
  occupancy : ctx.occupancy=hitCap j

abbrev StageParameters (ctx : Context) (j : ℕ) : Prop := StageParametersFrom ctx j j

private theorem StageParametersFrom.group_header {ctx : Context} {previous j : ℕ}
    (p : StageParametersFrom ctx previous j) :
    (CompressedSchedule.group j).score=ctx.group.score ∧
    (CompressedSchedule.group j).size=ctx.group.size :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp p.checked).1

theorem stage_sound_from {ctx : Context} {previous j n A lo hi : ℕ}
    (parameters : StageParametersFrom ctx previous j) (nonempty : 0 < ctx.group.size)
    (within : j < CompressedSchedule.count) (previousPositive : 0 < previous)
    (ordered : previous ≤ j) (unchanged : markedAt previous=markedAt j)
    (hardChecked : Simd.stage HardReplay.ops terminalHigh ctx.group ctx.old.hard=some ctx.saved.hard)
    (columns : ∀ m < 4,∀ up,ColumnChecked ctx m up)
    (prior : (unitRead ctx.old).Sound Grid.Q n A lo (level previous) false (priorAt 0) (markedAt previous) weight)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31552) (side : A=n^2 ∨ A=n*(n+1)) :
    (unitRead ctx.saved).Sound Grid.Q n A lo (level (j+1)) false (priorAt 0) (markedAt (j+1)) weight := by
  let B := priorAt 0
  let P := markedAt j
  let fresh := block j
  obtain ⟨score,size⟩ := parameters.group_header
  have nextScore : ctx.group.score=level (j+1) := score.symm.trans (group_score j)
  have cert : Greaves.GroupCertificate Grid.Q terminalHigh fresh ctx.group 1 :=
    freezeGroup_cert (certified j) parameters.checked
  have pNonempty : 0 < (CompressedSchedule.group j).size := by rwa [size]
  have apart : Disjoint (B∪P) fresh := by rw [show B∪P=priorAt j from markedAt_union j]; exact priorAt_disjoint j
  have primes (p : ℕ) (inside : p∈B∪P) : p.Prime := by
    rcases mem_union.mp inside with base | added
    · rw [show B=(5793:ℕ).primesBelow from priorAt_zero] at base
      exact (Nat.mem_primesBelow.mp base).2
    · exact (marks_at (j:=j) within.le added).1
  have newer : ctx.level ≤ ctx.group.score := by
    rw [parameters.previousLevel,nextScore]
    exact level_mono (ordered.trans (Nat.le_succ _))
  have ripe : 0 < ctx.level := by
    rw [parameters.previousLevel]
    exact (show 0 < level 1 by decide).trans_le (level_mono previousPositive)
  have rebate : 944 ≤ ctx.group.score := by
    rw [nextScore]
    exact (show 944 ≤ level 1 by decide).trans (level_mono (by omega : 1 ≤ j+1))
  have oldCap (p : ℕ) (inside : p∈P) : 0 ≤ weight p ∧ weight p ≤ (ctx.previousWeight:ℝ) := by
    change p∈markedAt j at inside
    rw [←unchanged] at inside
    obtain ⟨seen,notBase⟩ := mem_sdiff.mp inside
    obtain ⟨i,older,member⟩ := enters_before seen notBase
    rw [weight_on_block ((older.trans_le ordered).trans within) member,group_score,parameters.previousWeight]
    refine ⟨Nat.cast_nonneg _,by exact_mod_cast Nat.sub_le_sub_right (level_mono (by omega : i+1 ≤ previous)) 944⟩
  have capped : ctx.previousWeight ≤ ctx.group.score-944 := by
    rw [parameters.previousWeight]
    exact Nat.sub_le_sub_right (parameters.previousLevel ▸ newer) _
  have newWeight (p : ℕ) (inside : p∈fresh) : weight p=((ctx.group.score-944:ℕ):ℝ) := by
    rw [weight_on_block within inside,score]
  have nowCap (p : ℕ) (inside : p∈P∪fresh) : 0 ≤ weight p ∧ weight p ≤ ((ctx.group.score-944:ℕ):ℝ) := by
    rcases mem_union.mp inside with older | newer
    · exact ⟨(oldCap p older).1,(oldCap p older).2.trans (Nat.cast_le.mpr capped)⟩
    · rw [newWeight p newer]
      exact ⟨Nat.cast_nonneg _,le_rfl⟩
  have actualCount (x : ℕ) (inside : x∈SieveMass.halfInterval n A) : (LegendreP2.Joint.hits fresh x).card ≤ ctx.occupancy := by
    rw [parameters.occupancy]
    exact hits_le band scope side inside
  have baseBound {d s : ℕ} (cell : TerminalCell lo B d s) :
      hardMass Grid.Q n A d B ≤ HardReplay.base.pos s := by
    rw [show B=(5793:ℕ).primesBelow from priorAt_zero] at cell ⊢
    exact (HardReplay.physical_hard (A:=A) large fits band cell).1
  have before : (unitRead ctx.old).Sound Grid.Q n A lo ctx.level false B P weight := by
    change (unitRead ctx.old).Sound Grid.Q n A lo ctx.level false (priorAt 0) (markedAt j) weight
    rw [parameters.previousLevel,←unchanged]
    exact prior
  have stepExact : (exactStep ctx).Sound Grid.Q n A lo ctx.group.score false B (P∪fresh) weight :=
    TerminalWords.advance_sound before cert (by decide)
      (parameters.occupancy ▸ hitCap_pos within pNonempty) apart primes newer (Or.inr ripe) rebate
      (fun required => by
        have yes : (CompressedSchedule.group j).size*(CompressedSchedule.group j).score ≤ terminalHigh := by rwa [size,score]
        rw [←size]
        exact block_card yes) oldCap capped newWeight actualCount HardReplay.base (fun cell => baseBound cell)
  have native := hardChecked
  rw [HardReplay.ops_eq,Simd.leanWords_eq] at native
  have same : Simd.Agrees Simd.words terminalHigh (unitRead ctx.old).hard ctx.old.hard := fun _ _ => ⟨rfl,rfl⟩
  have packedHard {d s : ℕ} (cell : TerminalCell lo (B∪(P∪fresh)) d s) :
      hardMass Grid.Q n A d (B∪(P∪fresh)) ≤ (unitRead ctx.saved).hard.pos s ∧
      -hardMass Grid.Q n A d (B∪(P∪fresh)) ≤ (unitRead ctx.saved).hard.neg s := by
    obtain ⟨p,m⟩ := Simd.stage_agrees Simd.words_correct cert.score_pos same native s cell.live
    rw [←union_assoc] at cell ⊢
    have bound := terminal_hard_step_sound (by decide) cert apart primes cell (unitRead ctx.old).hard
      (fun c => before.hard c)
    rwa [p,m] at bound
  have result := physical_stage cert.score_pos stepExact (fun c => packedHard c) (fun c => baseBound c) nowCap columns
  simpa only [nextScore,show P∪fresh=markedAt (j+1) from markedAt_step j] using result

theorem stage_sound {ctx : Context} {j n A lo hi : ℕ}
    (parameters : StageParameters ctx j) (nonempty : 0 < ctx.group.size)
    (within : j < CompressedSchedule.count) (jpositive : 0 < j)
    (hardChecked : Simd.stage HardReplay.ops terminalHigh ctx.group ctx.old.hard=some ctx.saved.hard)
    (columns : ∀ m < 4,∀ up,ColumnChecked ctx m up)
    (prior : (unitRead ctx.old).Sound Grid.Q n A lo (level j) false (priorAt 0) (markedAt j) weight)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31552) (side : A=n^2 ∨ A=n*(n+1)) :
    (unitRead ctx.saved).Sound Grid.Q n A lo (level (j+1)) false (priorAt 0) (markedAt (j+1)) weight :=
  stage_sound_from parameters nonempty within jpositive le_rfl rfl hardChecked columns prior large fits band scope side

theorem stage_sound_recorded {ctx : Context} {j n A lo hi : ℕ}
    (parameters : StageParametersFrom ctx (recordedStage j) j) (nonempty : 0 < ctx.group.size)
    (within : j < CompressedSchedule.count) (previousPositive : 0 < recordedStage j)
    (hardChecked : Simd.stage HardReplay.ops terminalHigh ctx.group ctx.old.hard=some ctx.saved.hard)
    (columns : ∀ m < 4,∀ up,ColumnChecked ctx m up)
    (prior : (unitRead ctx.old).Sound Grid.Q n A lo (level (recordedStage j)) false
      (priorAt 0) (markedAt (recordedStage j)) weight)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31552) (side : A=n^2 ∨ A=n*(n+1)) :
    (unitRead ctx.saved).Sound Grid.Q n A lo (level (j+1)) false (priorAt 0) (markedAt (j+1)) weight :=
  stage_sound_from parameters nonempty within previousPositive (recordedStage_le j)
    (recordedStage_marked j) hardChecked columns prior large fits band scope side

private theorem firstBlock : block 0=Pilot.firstMarkedPrimes := by
  have included : Pilot.firstMarkedPrimes ⊆ block 0 := by
    intro p hp
    obtain ⟨prime,lower,upper⟩ := Pilot.firstMarked_mem.mp hp
    have hlow : Cutpoints.edge 1600 ≤ (p:ℝ) := by
      by_contra! reverse
      exact lower.not_ge ((scored_iff p 1600).mpr reverse.le)
    have high : (p:ℝ) < Cutpoints.edge 1601 :=
      lt_of_le_of_ne ((scored_iff p 1601).mp upper) (PrimeMass.no_endpoint_prime prime (by decide))
    change p∈MarkBuckets.bucket 1600 1601
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor high.le)),prime,hlow,high⟩
  have four : (block 0).card=4 := (block_card (j:=0) (by decide +kernel)).trans (by decide +kernel)
  exact (eq_of_subset_of_card_le included (four.trans (by decide : 4=Pilot.firstMarkedPrimes.card)).le).symm

theorem first_state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n) :
    (unitRead PackedUnitTruncation.MarkHigher1601.output).Sound Grid.Q n A lo (level 1) false
      (priorAt 0) (markedAt 1) weight := by
  have firstMarked : markedAt 1=Pilot.firstMarkedPrimes := by
    rw [←markedAt_step 0,show markedAt 0=∅ by simp [markedAt],empty_union,firstBlock]
  rw [show level 1=1601 by decide,priorAt_zero,firstMarked]
  apply PackedUnitTruncation.MarkHigher1601.output_sound large fits band
  intro p hp
  have inGroup : p∈block 0 := by rwa [firstBlock]
  exact (weight_on_block (by decide) inGroup).trans (by rfl)

#print axioms stage_sound
#print axioms stage_sound_from
#print axioms stage_sound_recorded
#print axioms first_state

end
end OppermannP2.HalfTerminalQuadratic.PackedUnitSchedule
