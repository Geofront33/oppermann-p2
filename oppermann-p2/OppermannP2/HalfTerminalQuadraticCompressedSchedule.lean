import OppermannP2.HalfTerminalQuadraticGapSchedule
import OppermannP2.HalfTerminalQuadraticCompressedHead

/-! Certified groups for the compressed bridge, before rounding or packing any
of the physical states. The schedule serves both half intervals in all rows. -/

namespace OppermannP2.HalfTerminalQuadratic.CompressedSchedule

open Finset LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.MarkBuckets (bucket)
open LegendreP2.Joint (hits)
open LegendreP2.Joint.PrimeSegments (scoreAt)
open Greaves (GroupCertificate)
open SieveMass (halfInterval)
open HalfJoint (hardMass)
open private metadata from OppermannP2.HalfTerminalQuadraticNarrowBank
open private score_members from OppermannP2.HalfTerminalQuadraticRowCost
open private lt_edge from LegendreP2.JointWindow

set_option Elab.async false
set_option maxRecDepth 15000

abbrev count : ℕ := 3360

def cutAt (j : ℕ) : ℕ :=
  if j ≤ 1216 then 1600+j
  else if j ≤ 1312 then 2816+4*(j-1216)
  else if j ≤ 2912 then 3200+2*(j-1312)
  else 6400+4*(j-2912)

theorem cutAt_mono : Monotone cutAt := by
  intro a b order
  unfold cutAt
  split_ifs <;> omega

private theorem cutAt_early {j : ℕ} (early : j<1216) : cutAt (j+1)≤2816 := by
  unfold cutAt
  split_ifs <;> omega

private theorem cutAt_middle {j : ℕ} (low : 1216≤j) (high : j≤1312) : cutAt j=scoreAt (j-1216) := by
  unfold cutAt scoreAt
  split_ifs <;> omega

private theorem cutAt_implicit_start {j : ℕ} (late : 1312≤j) : cutAt j=3200 ∨ 3202≤cutAt j := by
  unfold cutAt
  split_ifs <;> omega

private theorem cutAt_implicit_step {j : ℕ} (late : 1312≤j) : cutAt j+2≤cutAt (j+1) := by
  unfold cutAt
  split_ifs <;> omega

def level (j : ℕ) : ℕ :=
  if j=0 then 0 else if j≤1312 then cutAt j else Implicit.label (cutAt j)

noncomputable def block (j : ℕ) : Finset ℕ :=
  if j<1312 then bucket (cutAt j) (cutAt (j+1)) else Cutpoints.block (cutAt j) (cutAt (j+1))

def group (j : ℕ) : Group :=
  if j<1216 then (Greaves.First.cell (cutAt j) (cutAt (j+1))).group
  else if j<1312 then NarrowReplay.middleGroup (j-1216)
  else Implicit.group Grid.Q terminalHigh (cutAt j) (cutAt (j+1))

theorem certified (j : ℕ) : GroupCertificate Grid.Q terminalHigh (block j) (group j) 1 := by
  by_cases early : j<1216
  · simp only [group,block,ite_eq_left early,ite_eq_left (show j<1312 by omega)]
    have positive : 0<cutAt (j+1) := by unfold cutAt; split_ifs <;> omega
    exact Greaves.First.cell_certificate positive (cutAt_early early)
  by_cases middle : j<1312
  · simp only [group,block,ite_eq_right early,ite_eq_left middle]
    rw [cutAt_middle (by omega : 1216≤j) middle.le,cutAt_middle (j:=j+1) (by omega) (by omega),
      show j+1-1216=j-1216+1 by omega]
    exact NarrowReplay.middle_group_certified (by omega)
  · simp only [group,block,ite_eq_right early,ite_eq_right middle]
    exact Implicit.certified verified_joint_mass_edge (by decide)
      (cutAt_implicit_start (by omega)) (cutAt_implicit_step (by omega))

theorem group_score (j : ℕ) : (group j).score=level (j+1) := by
  unfold level
  simp only [ite_eq_right (show j+1≠0 by omega)]
  by_cases early : j<1216
  · simp only [group,ite_eq_left early,ite_eq_left (show j+1≤1312 by omega)]
    rfl
  by_cases middle : j<1312
  · simp only [group,ite_eq_right early,ite_eq_left middle,ite_eq_left (show j+1≤1312 by omega)]
    have label := (metadata ⟨j-1216,by omega⟩).1
    change (NarrowReplay.middleGroup (j-1216)).score=scoreAt (j-1216+1) at label
    rw [label,cutAt_middle (j:=j+1) (by omega) (by omega),show j+1-1216=j-1216+1 by omega]
  · simp only [group,ite_eq_right early,ite_eq_right middle,ite_eq_right (show ¬j+1≤1312 by omega)]
    rfl

theorem level_mono : Monotone level := by
  intro a b order
  unfold level Implicit.label ImplicitBlock.pad
  have cuts := cutAt_mono order
  split_ifs <;> omega

theorem level_bound {j : ℕ} (within : j≤count) : level j≤8193 :=
  (level_mono within).trans (by decide)

private theorem bank_card {j : ℕ} (bank : j<1312) : (block j).card=(group j).size := by
  by_cases early : j<1216
  · simp only [group,block,ite_eq_left bank,ite_eq_left early,
      Greaves.First.Descriptor.group,Greaves.First.cell]
    exact (congrArg Prod.fst (Greaves.Bank.numbers_eq (a:=cutAt j) (cutAt_early early))).symm
  · simp only [group,block,ite_eq_left bank,ite_eq_right early]
    rw [cutAt_middle (by omega : 1216≤j) bank.le,cutAt_middle (j:=j+1) (by omega) (by omega),
      show j+1-1216=j-1216+1 by omega]
    exact NarrowReplay.middle_group_size (by omega)

theorem block_card {j : ℕ} (needed : (group j).size*(group j).score≤terminalHigh) :
    (block j).card=(group j).size := by
  by_cases bank : j<1312
  · exact bank_card bank
  · have raw : group j=Implicit.group Grid.Q terminalHigh (cutAt j) (cutAt (j+1)) := by
      simp [group,bank,show ¬j<1216 by omega]
    rw [raw] at needed
    have positive := (certified j).score_pos
    rw [raw] at positive
    change 0<Implicit.label (cutAt (j+1)) at positive
    have excess := Nat.lt_mul_div_succ terminalHigh positive
    exact False.elim (excess.not_ge (by simpa [Implicit.group,Nat.mul_comm] using needed))

def minScore (j : ℕ) : ℕ := if j<1312 then cutAt j else Implicit.lowerLabel (cutAt j)

def hitCap (j : ℕ) : ℕ :=
  if j<1312 then min (2*31552/minScore j) (group j).size else 2*31552/minScore j

theorem hits_le {n A lo hi m j : ℕ} (band : InFiniteScore lo hi n) (scope : hi≤31552)
    (side : A=n^2 ∨ A=n*(n+1)) (member : m∈halfInterval n A) :
    (hits (block j) m).card≤hitCap j := by
  have positive : 0 < minScore j := by
    unfold minScore Implicit.lowerLabel cutAt ImplicitBlock.pad
    split_ifs <;> omega
  have scores (p : ℕ) (inside : p∈block j) : 2^(minScore j)≤p^128 := by
    by_cases bank : j<1312
    · simpa only [minScore,ite_eq_left bank] using
        (Nat.le_log2 (pow_ne_zero 128 ((certified j).primes p inside).ne_zero)).mp
          (score_members.mp (by simpa only [block,ite_eq_left bank] using inside)).2.1
    · simpa only [minScore,ite_eq_right bank] using
        Implicit.prime_from_lowerLabel verified_joint_mass_edge (cutAt_implicit_start (by omega))
          (by simpa only [block,ite_eq_right bank] using inside)
  have upper := hit_limit band scope side member positive (certified j).primes scores
  unfold hitCap
  split
  · exact le_min upper ((card_le_card (filter_subset _ _)).trans_eq (bank_card (by assumption)))
  · exact upper

noncomputable def priorAt (j : ℕ) : Finset ℕ :=
  if j<1312 then Greaves.First.prior (cutAt j) else NarrowReplay.implicitPrimes (cutAt j)

theorem priorAt_zero : priorAt 0=(5793:ℕ).primesBelow := by
  change Greaves.First.prior 1600=(5793:ℕ).primesBelow
  exact HardReplay.cutoff_eq

private theorem priorAt_bank {j : ℕ} (within : j≤1312) : priorAt j=Greaves.First.prior (cutAt j) := by
  by_cases early : j<1312
  · simp [priorAt,early]
  · have same : j=1312 := by omega
    subst j
    simpa only [priorAt,ite_eq_right (by decide : ¬1312<1312),show cutAt 1312=3200 by decide]
      using NarrowReplay.implicit_bank_start

theorem priorAt_union (j : ℕ) : priorAt j∪block j=priorAt (j+1) := by
  by_cases bank : j<1312
  · simp only [block,ite_eq_left bank,priorAt_bank bank.le,priorAt_bank (show j+1≤1312 by omega)]
    exact Greaves.First.prior_union (cutAt_mono (Nat.le_succ j))
  · simp only [block,priorAt,ite_eq_right bank,ite_eq_right (show ¬j+1<1312 by omega)]
    exact NarrowReplay.implicit_prior_union (by unfold cutAt; split_ifs <;> omega) (cutAt_mono (Nat.le_succ j))

theorem priorAt_disjoint (j : ℕ) : Disjoint (priorAt j) (block j) := by
  by_cases bank : j<1312
  · simp only [block,ite_eq_left bank,priorAt_bank bank.le]
    exact Greaves.First.bucket_disjoint.symm
  · simp only [block,priorAt,ite_eq_right bank]
    refine disjoint_left.mpr fun p earlier later => ?_
    have before := (Nat.mem_primesBelow.mp earlier).1
    have beyond := (mem_Ioc.mp (mem_filter.mp later).1).1
    change NarrowReplay.implicitCut (cutAt j) < p at beyond
    omega

theorem priorAt_mono : Monotone priorAt := by
  apply monotone_nat_of_le_succ
  intro j
  rw [←priorAt_union j]
  exact Finset.subset_union_left

private theorem block_disjoint {i j : ℕ} (order : i<j) : Disjoint (block i) (block j) := by
  have earlier : block i ⊆ priorAt (i+1) := by
    rw [←priorAt_union i]
    exact Finset.subset_union_right
  exact (priorAt_disjoint j).mono_left (earlier.trans (priorAt_mono order))

noncomputable def markedAt (j : ℕ) : Finset ℕ := priorAt j \ priorAt 0

theorem markedAt_union (j : ℕ) : priorAt 0∪markedAt j=priorAt j := by
  ext p
  have included (h : p∈priorAt 0) : p∈priorAt j := priorAt_mono (Nat.zero_le j) h
  simp only [markedAt,mem_union,mem_sdiff]
  tauto

theorem markedAt_step (j : ℕ) : markedAt j∪block j=markedAt (j+1) := by
  ext p
  have excludes (h : p∈block j) : p∉priorAt 0 := by
    intro old
    exact (disjoint_left.mp (priorAt_disjoint j)) (priorAt_mono (Nat.zero_le j) old) h
  unfold markedAt
  rw [←priorAt_union j]
  simp only [mem_union,mem_sdiff]
  tauto

private theorem enters_before {j p : ℕ} (present : p∈priorAt j) (notBase : p∉priorAt 0) :
    ∃ i<j,p∈block i := by
  induction j with
  | zero => exact False.elim (notBase present)
  | succ j ih =>
    rw [←priorAt_union j,mem_union] at present
    rcases present with earlier | newest
    · obtain ⟨i,prior,h⟩ := ih earlier
      exact ⟨i,prior.trans (Nat.lt_succ_self j),h⟩
    · exact ⟨j,Nat.lt_succ_self j,newest⟩

noncomputable def weight (p : ℕ) : ℝ := by
  classical
  exact if h : ∃ i : Fin count, p ∈ block i.val then
    ((group (Classical.choose h).val).score-944:ℕ) else 0

theorem weight_on_block {i p : ℕ} (within : i<count) (member : p∈block i) :
    weight p=((group i).score-944:ℕ) := by
  classical
  have found : ∃ i : Fin count,p∈block i.val := ⟨⟨i,within⟩,member⟩
  unfold weight
  rw [dite_eq_left found]
  have picked := Classical.choose_spec found
  have same : (Classical.choose found).val=i := by
    rcases lt_trichotomy (Classical.choose found).val i with earlier | equal | later
    · exact False.elim ((disjoint_left.mp (block_disjoint earlier)) picked member)
    · exact equal
    · exact False.elim ((disjoint_left.mp (block_disjoint later)) member picked)
  rw [same]

theorem marks_at {j p : ℕ} (within : j≤count) (member : p∈markedAt j) :
    p.Prime ∧ Greaves.score p<(level j:ℝ) ∧ Greaves.score p-944≤weight p := by
  obtain ⟨old,notBase⟩ := mem_sdiff.mp member
  obtain ⟨i,earlier,inGroup⟩ := enters_before old notBase
  have small : i<count := earlier.trans_le within
  have prime := (certified i).primes p inGroup
  have large : p≠2 := by
    intro equal
    subst p
    apply notBase
    rw [priorAt_zero]
    decide
  have power := (certified i).scored p inGroup
  have strict : p^128<2^(group i).score := by
    apply lt_of_le_of_ne power
    intro equal
    have divides : p ∣ 2^(group i).score := equal ▸ dvd_pow_self p (by decide : 128≠0)
    exact large ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow divides))
  have before : smallScore p < (group i).score :=
    (Nat.log2_lt (pow_ne_zero _ prime.ne_zero)).mpr strict
  have score := (lt_edge prime _).mpr ((BuchstabTwoCut.score_lt_edge prime).mp before)
  have later := level_mono (show i+1≤j by omega)
  have rebate : 944 ≤ (group i).score := by
    rw [group_score]
    exact (show 944 ≤ level 1 by decide).trans (level_mono (by omega : 1 ≤ i+1))
  refine ⟨prime,score.trans_le ?_,?_⟩
  · rw [group_score]
    exact_mod_cast later
  · rw [weight_on_block small inGroup,Nat.cast_sub rebate]
    simpa only [Nat.cast_ofNat] using sub_le_sub_right score.le (944:ℝ)

theorem hitCap_pos {j : ℕ} (within : j<count) (nonempty : 0<(group j).size) : 0 < hitCap j := by
  have lower : 0 < minScore j := by
    unfold minScore Implicit.lowerLabel cutAt ImplicitBlock.pad
    split_ifs <;> omega
  have bound := cutAt_mono (show j≤count by omega)
  have upper : minScore j≤2*31552 := by
    have final : cutAt count=8192 := by decide
    rw [final] at bound
    unfold minScore Implicit.lowerLabel
    split_ifs <;> omega
  unfold hitCap
  split
  · exact lt_min (Nat.div_pos upper lower) nonempty
  · exact Nat.div_pos upper lower

theorem skip_empty {j : ℕ} (empty : (group j).size=0) : markedAt (j+1)=markedAt j := by
  have bank : j<1312 := by
    by_contra! later
    simp [group,show ¬j<1216 by omega,show ¬j<1312 by omega,Implicit.group] at empty
  have noPrimes := card_eq_zero.mp ((bank_card bank).trans empty)
  rw [←markedAt_step,noPrimes,union_empty]

/-- Empty blocks may be skipped while preserving the last nonempty state and weight. -/
theorem advance_sound_from {n A lo hi previous j : ℕ} {old : TerminalWords} {baseWords : Table}
    (within : j<count) (nonempty : 0<(group j).size)
    (order : previous≤j) (unchanged : markedAt previous=markedAt j)
    (band : InFiniteScore lo hi n) (scope : hi≤31552) (side : A=n^2 ∨ A=n*(n+1))
    (prior : old.Sound Grid.Q n A lo (level previous) (decide (previous=0)) (priorAt 0) (markedAt previous) weight)
    (baseBound : ∀ {d s},TerminalCell lo (priorAt 0) d s →
      hardMass Grid.Q n A d (priorAt 0) ≤ baseWords.pos s) :
    (old.advanceLocal baseWords (decide (previous=0)) Grid.Q (level previous) (level previous-944) (hitCap j) (group j)).Sound
      Grid.Q n A lo (level (j+1)) false (priorAt 0) (markedAt (j+1)) weight := by
  rw [unchanged] at prior
  have disjoint : Disjoint (priorAt 0∪markedAt j) (block j) := by rw [markedAt_union]; exact priorAt_disjoint j
  have oldPrimes (p : ℕ) (member : p∈priorAt 0∪markedAt j) : p.Prime := by
    rw [mem_union,priorAt_zero] at member
    exact member.elim (fun h => (Nat.mem_primesBelow.mp h).2) (fun h => (marks_at within.le h).1)
  have next : level previous≤(group j).score :=
    (level_mono (order.trans (Nat.le_succ j))).trans_eq (group_score _).symm
  have start : decide (previous=0)=true ∨ 0<level previous := by
    by_cases zero : previous=0
    · exact Or.inl (by simp [zero])
    · exact Or.inr ((show 0<level 1 by decide).trans_le (level_mono (by omega : 1 ≤ previous)))
  have enough : 944≤(group j).score := by
    rw [group_score]
    exact (show 944≤level 1 by decide).trans (level_mono (by omega : 1 ≤ j+1))
  have weights (p : ℕ) (oldMember : p∈markedAt j) : 0≤weight p ∧ weight p≤((level previous-944:ℕ):ℝ) := by
    rw [←unchanged] at oldMember
    obtain ⟨seen,notBase⟩ := mem_sdiff.mp oldMember
    obtain ⟨i,earlier,inGroup⟩ := enters_before seen notBase
    have ordered := level_mono (show i+1≤previous by omega)
    rw [weight_on_block ((earlier.trans_le order).trans within) inGroup,group_score]
    exact ⟨Nat.cast_nonneg _,by exact_mod_cast Nat.sub_le_sub_right ordered 944⟩
  have sound := TerminalWords.advance_sound prior (certified j) (by decide) (hitCap_pos within nonempty)
    disjoint oldPrimes next start enough block_card weights (Nat.sub_le_sub_right next _)
    (fun _ h => weight_on_block within h) (fun _ h => hits_le band scope side h) baseWords baseBound
  simpa only [group_score,markedAt_step] using TerminalWords.advanceLocal_sound sound

theorem advance_sound {n A lo hi j : ℕ} {old : TerminalWords} {baseWords : Table}
    (within : j<count) (nonempty : 0<(group j).size)
    (band : InFiniteScore lo hi n) (scope : hi≤31552) (side : A=n^2 ∨ A=n*(n+1))
    (prior : old.Sound Grid.Q n A lo (level j) (decide (j=0)) (priorAt 0) (markedAt j) weight)
    (baseBound : ∀ {d s},TerminalCell lo (priorAt 0) d s →
      hardMass Grid.Q n A d (priorAt 0) ≤ baseWords.pos s) :
    (old.advanceLocal baseWords (decide (j=0)) Grid.Q (level j) (level j-944) (hitCap j) (group j)).Sound
      Grid.Q n A lo (level (j+1)) false (priorAt 0) (markedAt (j+1)) weight :=
  advance_sound_from within nonempty le_rfl rfl band scope side prior baseBound

def active (j : ℕ) : Prop := j=0 ∨ 0<(group (j-1)).size

instance (j : ℕ) : Decidable (active j) := by unfold active; infer_instance

/-- The last recorded state at or below a nominal stage. -/
def recordedStage (j : ℕ) : ℕ := Nat.findGreatest active j

theorem recordedStage_le (j : ℕ) : recordedStage j≤j := Nat.findGreatest_le _

theorem recordedStage_active (j : ℕ) : active (recordedStage j) :=
  Nat.findGreatest_spec (P:=active) (Nat.zero_le j) (Or.inl rfl)

theorem recordedStage_marked (j : ℕ) : markedAt (recordedStage j)=markedAt j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    by_cases present : active (j+1)
    · rw [recordedStage,Nat.findGreatest_eq present]
    · have empty : (group j).size=0 := by
        by_contra! positive
        exact present (Or.inr (by simpa using Nat.pos_of_ne_zero positive))
      unfold recordedStage at *
      rw [Nat.findGreatest_of_not present,ih,skip_empty empty]

/-- Replay only nonempty sieve stages. The storage check for a stage may be
implemented by one packed operation or by several checked column pieces. -/
theorem recordedState_of_replay {n A lo hi : ℕ} (band : InFiniteScore lo hi n)
    (scope : hi≤31552) (side : A=n^2 ∨ A=n*(n+1)) (saved : ℕ → TerminalWords) (baseWords : Table)
    (baseBound : ∀ {d s},TerminalCell lo (priorAt 0) d s →
      hardMass Grid.Q n A d (priorAt 0) ≤ baseWords.pos s)
    (seed : (saved 0).Sound Grid.Q n A lo (level 0) true (priorAt 0) (markedAt 0) weight)
    (replay : ∀ j, j<count → (group j).size>0 →
      ((saved (recordedStage j)).advanceLocal baseWords (decide (recordedStage j=0))
        Grid.Q (level (recordedStage j)) (level (recordedStage j)-944) (hitCap j) (group j)).Sound
          Grid.Q n A lo (level (j+1)) false (priorAt 0) (markedAt (j+1)) weight →
      (saved (j+1)).Sound Grid.Q n A lo (level (j+1)) false (priorAt 0) (markedAt (j+1)) weight) :
    ∀ j≤count, (saved (recordedStage j)).Sound Grid.Q n A lo (level (recordedStage j))
      (decide (recordedStage j=0)) (priorAt 0) (markedAt (recordedStage j)) weight := by
  intro j within
  induction j with
  | zero => exact seed
  | succ j ih =>
    by_cases present : active (j+1)
    · have nonempty : 0<(group j).size := by simpa [active] using present
      have old := ih (by omega)
      have step := advance_sound_from (by omega : j<count) nonempty (recordedStage_le j)
        (recordedStage_marked j) band scope side old baseBound
      rw [recordedStage,Nat.findGreatest_eq present]
      simpa only [Nat.succ_ne_zero,decide_false] using replay j (by omega) nonempty step
    · have old := ih (by omega)
      unfold recordedStage at old ⊢
      rw [Nat.findGreatest_of_not present]
      exact old

/-- The common stage selected for an absolute head score. -/
def headStage (k : ℕ) : ℕ := Nat.findGreatest (fun j => level j≤k ∧ active j) count

theorem headStage_in (k : ℕ) : headStage k≤count := Nat.findGreatest_le _

theorem headStage_eligible {lo k : ℕ} (lower : 29504≤lo) (head : k≤9236) :
    prefixEligible lo k 7440 (level (headStage k)) ∧ active (headStage k) := by
  have zero : level 0≤k ∧ active 0 := by exact ⟨Nat.zero_le _,Or.inl rfl⟩
  have latest : level (headStage k)≤k ∧ active (headStage k) :=
    Nat.findGreatest_spec (P:=fun j => level j≤k ∧ active j) (Nat.zero_le count) zero
  exact ⟨(CompressedHead.eligible_iff lower head).2 latest.1,latest.2⟩

theorem le_headStage {k j : ℕ} (within : j≤count) (score : level j≤k) (live : active j) :
    j≤headStage k := Nat.le_findGreatest within ⟨score,live⟩

/-- Arithmetic address of the head stage before skipping empty prime groups. -/
def headSlot (k : ℕ) : ℕ :=
  if k≤2816 then k-1600
  else if k≤3202 then 1216+(k-2816)/4
  else if k≤6401 then 1312+(k-3201)/2
  else min count (2912+(k-6401)/4)

theorem headSlot_in (k : ℕ) : headSlot k≤count := by
  unfold headSlot count
  split_ifs <;> omega

theorem level_late {j : ℕ} (late : 1312<j) (within : j≤count) : level j=cutAt j+1 := by
  have lower := cutAt_mono (show 1313≤j by omega)
  have upper := cutAt_mono within
  rw [show cutAt 1313=3202 by decide] at lower
  rw [show cutAt count=8192 by decide] at upper
  unfold level Implicit.label ImplicitBlock.pad
  simp only [ite_eq_right (show j≠0 by omega),ite_eq_right (show ¬j≤1312 by omega)]
  omega

theorem headSlot_score (k : ℕ) : level (headSlot k)≤k := by
  unfold headSlot
  split_ifs with small middle late
  · unfold level cutAt
    split_ifs <;> omega
  · unfold level cutAt
    split_ifs <;> omega
  · rw [level_late (j:=1312+(k-3201)/2) (by omega) (by unfold count; omega)]
    unfold cutAt
    split_ifs <;> omega
  · rw [level_late (j:=min count (2912+(k-6401)/4)) (by unfold count; omega) (min_le_left _ _)]
    unfold cutAt count
    split_ifs <;> omega

theorem headSlot_recorded_score (k : ℕ) : level (recordedStage (headSlot k))≤k :=
  (level_mono (recordedStage_le _)).trans (headSlot_score k)

local instance (lo k slack v : ℕ) : Decidable (prefixEligible lo k slack v) := by
  unfold prefixEligible
  infer_instance

/-- All width-four rows can select a tail stage from the last row's relative score. -/
def tailStage (relative slack : ℕ) : ℕ := Nat.findGreatest
  (fun j => prefixEligible 31164 (8193+relative) slack (level j) ∧ active j) count

theorem tailStage_in (relative slack : ℕ) : tailStage relative slack≤count := Nat.findGreatest_le _

theorem tailStage_eligible {lo k relative slack : ℕ} (tail : 8193≤k) (fits : relative<22503)
    (same : (k:ℤ)-lo=((8193+relative:ℕ):ℤ)-31164) :
    prefixEligible lo k slack (level (tailStage relative slack)) ∧ active (tailStage relative slack) := by
  have zero : prefixEligible 31164 (8193+relative) slack (level 0) ∧ active 0 := by
    constructor
    · unfold prefixEligible level
      simp only [ite_true]
      omega
    · exact Or.inl rfl
  have latest : prefixEligible 31164 (8193+relative) slack (level (tailStage relative slack)) ∧
      active (tailStage relative slack) :=
    Nat.findGreatest_spec (P:=fun j => prefixEligible 31164 (8193+relative) slack (level j) ∧ active j)
      (Nat.zero_le count) zero
  have levels := level_bound (tailStage_in relative slack)
  exact ⟨(cutoff_tail_eligible levels tail (by omega) same).2 latest.1,latest.2⟩

#print axioms certified
#print axioms block_card
#print axioms hits_le
#print axioms markedAt_union
#print axioms marks_at
#print axioms advance_sound_from
#print axioms advance_sound
#print axioms recordedState_of_replay
#print axioms headStage_eligible
#print axioms headSlot_recorded_score
#print axioms tailStage_eligible

end OppermannP2.HalfTerminalQuadratic.CompressedSchedule
