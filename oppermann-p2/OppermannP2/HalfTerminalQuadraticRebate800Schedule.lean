import OppermannP2.HalfTerminalQuadraticCompressedSchedule
import OppermannP2.HalfTerminalQuadraticRebate

/-! Exact blocks through 3200 and merged implicit blocks through 8192 at rebate 800. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate800Schedule

open Finset LegendreP2 LegendreP2.FiniteSieve LegendreP2.Joint
open LegendreP2.MarkBuckets (bucket)
open Greaves (GroupCertificate)
open SieveMass (halfInterval)
open private score_members from OppermannP2.HalfTerminalQuadraticRowCost
open private lt_edge from LegendreP2.JointWindow
open private bank_card from OppermannP2.HalfTerminalQuadraticCompressedSchedule

set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 0

abbrev count : ℕ := 2336

def cutAt (j : ℕ) : ℕ :=
  if j ≤ 1216 then 1600+j else if j ≤ 2112 then 2816+4*(j-1216) else 6400+8*(j-2112)

theorem cutAt_mono : Monotone cutAt := by
  intro a b order
  unfold cutAt
  split_ifs <;> omega

theorem cutAt_bank {j : ℕ} (bank : j ≤ 1312) : cutAt j=CompressedSchedule.cutAt j := by
  unfold cutAt CompressedSchedule.cutAt
  split_ifs <;> omega

def level (j : ℕ) : ℕ :=
  if j=0 then 0 else if j ≤ 1312 then cutAt j else Implicit.label (cutAt j)

def group (j : ℕ) : Group :=
  if j < 1312 then CompressedSchedule.group j else Implicit.group Grid.Q terminalHigh (cutAt j) (cutAt (j+1))

noncomputable def block (j : ℕ) : Finset ℕ :=
  if j < 1312 then bucket (cutAt j) (cutAt (j+1)) else Cutpoints.block (cutAt j) (cutAt (j+1))

private theorem bank_block {j : ℕ} (bank : j < 1312) : block j=CompressedSchedule.block j := by
  simp only [block,CompressedSchedule.block,ite_eq_left bank,cutAt_bank bank.le,cutAt_bank bank]

private theorem implicit_start {j : ℕ} (late : 1312 ≤ j) : cutAt j=3200 ∨ 3202 ≤ cutAt j := by
  unfold cutAt
  split_ifs <;> omega

private theorem implicit_step {j : ℕ} (late : 1312 ≤ j) : cutAt j+2 ≤ cutAt (j+1) := by
  unfold cutAt
  split_ifs <;> omega

theorem certified (j : ℕ) : GroupCertificate Grid.Q terminalHigh (block j) (group j) 1 := by
  by_cases bank : j < 1312
  · rw [bank_block bank,group,ite_eq_left bank]
    exact CompressedSchedule.certified j
  · simp only [group,block,ite_eq_right bank]
    exact Implicit.certified verified_joint_mass_edge (by decide) (implicit_start (by omega)) (implicit_step (by omega))

theorem group_score (j : ℕ) : (group j).score=level (j+1) := by
  by_cases bank : j < 1312
  · rw [group,ite_eq_left bank,CompressedSchedule.group_score]
    simp only [level,CompressedSchedule.level,Nat.succ_ne_zero,ite_false,cutAt_bank bank]
  · simp only [level,Nat.succ_ne_zero,ite_false,ite_eq_right (show ¬j+1 ≤ 1312 by omega),group,ite_eq_right bank]
    rfl

theorem level_mono : Monotone level := by
  intro a b order
  have cuts := cutAt_mono order
  unfold level Implicit.label ImplicitBlock.pad
  split_ifs <;> omega

theorem level_bound {j : ℕ} (within : j ≤ count) : level j ≤ 8193 :=
  (level_mono within).trans (by decide)

def minScore (j : ℕ) : ℕ := if j < 1312 then cutAt j else Implicit.lowerLabel (cutAt j)

def hitCap (j : ℕ) : ℕ :=
  if j < 1312 then min (2*31296/minScore j) (group j).size else 2*31296/minScore j

theorem hits_le {n A lo hi m j : ℕ} (band : InFiniteScore lo hi n) (scope : hi ≤ 31296)
    (side : A=n^2 ∨ A=n*(n+1)) (member : m∈halfInterval n A) :
    (hits (block j) m).card ≤ hitCap j := by
  have positive : 0 < minScore j := by
    unfold minScore Implicit.lowerLabel ImplicitBlock.pad cutAt
    split_ifs <;> omega
  have scores (p : ℕ) (inside : p∈block j) : 2^(minScore j) ≤ p^128 := by
    by_cases bank : j < 1312
    · simpa only [minScore,ite_eq_left bank] using
        (Nat.le_log2 (pow_ne_zero 128 ((certified j).primes p inside).ne_zero)).mp
          (score_members.mp (by simpa only [block,ite_eq_left bank] using inside)).2.1
    · simpa only [minScore,ite_eq_right bank] using
        Implicit.prime_from_lowerLabel verified_joint_mass_edge (implicit_start (by omega))
          (by simpa only [block,ite_eq_right bank] using inside)
  have upper := hit_limit band scope side member positive (certified j).primes scores
  by_cases bank : j < 1312
  · rw [hitCap,ite_eq_left bank]
    refine le_min upper ((card_le_card (filter_subset _ _)).trans_eq ?_)
    rw [bank_block bank,group,ite_eq_left bank]
    exact bank_card bank
  · simpa only [hitCap,ite_eq_right bank] using upper

noncomputable def priorAt (j : ℕ) : Finset ℕ :=
  if j<1312 then Greaves.First.prior (cutAt j) else NarrowReplay.implicitPrimes (cutAt j)

theorem priorAt_zero : priorAt 0=(5793:ℕ).primesBelow := HardReplay.cutoff_eq

private theorem priorAt_exact {j : ℕ} (within : j≤1312) : priorAt j=Greaves.First.prior (cutAt j) := by
  by_cases early : j<1312
  · simp only [priorAt,ite_eq_left early]
  have seam : j=1312 := by omega
  subst j
  exact NarrowReplay.implicit_bank_start

theorem priorAt_union (j : ℕ) : priorAt j∪block j=priorAt (j+1) := by
  by_cases bank : j<1312
  · simp only [block,ite_eq_left bank,priorAt_exact bank.le,priorAt_exact (show j+1≤1312 by omega)]
    exact Greaves.First.prior_union (cutAt_mono (Nat.le_succ j))
  · simp only [block,priorAt,ite_eq_right bank,ite_eq_right (show ¬j+1<1312 by omega)]
    exact NarrowReplay.implicit_prior_union (by unfold cutAt; split_ifs <;> omega) (cutAt_mono (Nat.le_succ j))

theorem priorAt_disjoint (j : ℕ) : Disjoint (priorAt j) (block j) := by
  by_cases bank : j<1312
  · simp only [block,ite_eq_left bank,priorAt_exact bank.le]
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
  have first : block i ⊆ priorAt (i+1) := by rw [←priorAt_union i]; exact Finset.subset_union_right
  exact (priorAt_disjoint j).mono_left (first.trans (priorAt_mono order))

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

theorem enters_before {j p : ℕ} (present : p∈priorAt j) (notBase : p∉priorAt 0) :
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
  exact if h : ∃ i : Fin count, p∈block i.val then ((group (Classical.choose h).val).score-800:ℕ) else 0

theorem weight_on_block {i p : ℕ} (within : i<count) (member : p∈block i) :
    weight p=((group i).score-800:ℕ) := by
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
    p.Prime ∧ Greaves.score p<(level j:ℝ) ∧ Greaves.score p-800≤weight p := by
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
    have divides : p∣2^(group i).score := equal ▸ dvd_pow_self p (by decide : 128≠0)
    exact large ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow divides))
  have before : smallScore p < (group i).score :=
    (Nat.log2_lt (pow_ne_zero _ prime.ne_zero)).mpr strict
  have score := (lt_edge prime _).mpr ((BuchstabTwoCut.score_lt_edge prime).mp before)
  have later := level_mono (show i+1≤j by omega)
  have rebate : 800≤(group i).score := by
    rw [group_score]
    exact (show 800 ≤ level 1 by decide).trans (level_mono (by omega : 1 ≤ i+1))
  refine ⟨prime,score.trans_le ?_,?_⟩
  · rw [group_score]
    exact_mod_cast later
  · rw [weight_on_block small inGroup,Nat.cast_sub rebate]
    simpa only [Nat.cast_ofNat] using sub_le_sub_right score.le (800:ℝ)


def active (j : ℕ) : Prop := j=0 ∨ 0 < (group (j-1)).size

instance (j : ℕ) : Decidable (active j) := by unfold active; infer_instance

def recordedStage (j : ℕ) : ℕ := Nat.findGreatest active j

theorem recordedStage_le (j : ℕ) : recordedStage j ≤ j := Nat.findGreatest_le _

theorem recordedStage_active (j : ℕ) : active (recordedStage j) :=
  Nat.findGreatest_spec (P:=active) (Nat.zero_le j) (Or.inl rfl)

theorem skip_empty {j : ℕ} (empty : (group j).size=0) : markedAt (j+1)=markedAt j := by
  have bank : j < 1312 := by
    by_contra! late
    simp [group,show ¬j < 1312 by omega,Implicit.group] at empty
  have exactSize : (block j).card=(group j).size := by
    rw [bank_block bank,group,ite_eq_left bank]
    exact bank_card bank
  have noPrimes := Finset.card_eq_zero.mp (exactSize.trans empty)
  rw [←markedAt_step,noPrimes,union_empty]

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

def headSlot (k : ℕ) : ℕ :=
  if k ≤ 2816 then k-1600
  else if k ≤ 3204 then 1216+(min k 3200-2816)/4
  else if k ≤ 6401 then 1312+(k-3201)/4
  else min count (2112+(k-6401)/8)

theorem headSlot_in (k : ℕ) : headSlot k ≤ count := by
  unfold headSlot count
  split_ifs <;> omega

theorem level_late {j : ℕ} (late : 1312 < j) (within : j ≤ count) : level j=cutAt j+1 := by
  have lower := cutAt_mono (show 1313≤j by omega)
  have upper := cutAt_mono within
  rw [show cutAt 1313=3204 by decide] at lower
  rw [show cutAt count=8192 by decide] at upper
  unfold level Implicit.label ImplicitBlock.pad
  simp only [ite_eq_right (show j≠0 by omega),ite_eq_right (show ¬j≤1312 by omega)]
  omega

theorem headSlot_score (k : ℕ) : level (headSlot k) ≤ k := by
  unfold headSlot
  split_ifs with small middle late
  · unfold level cutAt
    split_ifs <;> omega
  · unfold level cutAt
    split_ifs <;> omega
  · rw [level_late (j:=1312+(k-3201)/4) (by omega) (by unfold count; omega)]
    unfold cutAt
    split_ifs <;> omega
  · rw [level_late (j:=min count (2112+(k-6401)/8)) (by unfold count; omega) (min_le_left _ _)]
    unfold cutAt count
    split_ifs <;> omega

theorem headSlot_recorded_score (k : ℕ) : level (recordedStage (headSlot k)) ≤ k :=
  (level_mono (recordedStage_le _)).trans (headSlot_score k)

abbrev State (n A lo slot : ℕ) (words : TerminalWords) : Prop :=
  Rebate.Sound 400 Grid.Q n A lo (level (recordedStage slot)) (decide (recordedStage slot=0))
    (priorAt 0) (markedAt (recordedStage slot)) weight words

/-- All recorded states follow from the seed and the transitions of the nonempty stages. -/
theorem states_of_replay {n A lo : ℕ} (saved : ℕ → TerminalWords)
    (seed : State n A lo 0 (saved 0))
    (replay : ∀ j < count, 0 < (group j).size → State n A lo j (saved (recordedStage j)) →
      Rebate.Sound 400 Grid.Q n A lo (level (j+1)) false (priorAt 0) (markedAt (j+1)) weight (saved (j+1))) :
    ∀ j ≤ count, State n A lo j (saved (recordedStage j)) := by
  intro j bounded
  induction j with
  | zero => exact seed
  | succ j ih =>
    by_cases present : active (j+1)
    · have nonempty : 0 < (group j).size := by simpa [active] using present
      have step := replay j (by omega) nonempty (ih (by omega))
      unfold State
      rw [recordedStage,Nat.findGreatest_eq present]
      simpa only [Nat.succ_ne_zero,decide_false] using step
    · have prior := ih (by omega)
      unfold State recordedStage at prior ⊢
      rw [Nat.findGreatest_of_not present]
      exact prior

/-- Every candidate offset from the native replay fits at both physical row widths. -/
theorem address_fits {lo hi k offset : ℕ} (wide : hi ≤ 31296) (span : hi ≤ lo+4) (before : k < hi-400) (off : offset ≤ 512) :
    feeAddress lo k offset ≤ terminalHigh := by
  unfold feeAddress terminalHigh
  omega

theorem quote {n A lo hi slot p offset fee : ℕ} {words : TerminalWords}
    (lower : 29504 ≤ lo) (order : lo ≤ hi) (upper : hi ≤ 31296) (span : hi ≤ lo+4)
    (prime : p.Prime) (roughPrime : 5793 ≤ p) (last : (p:ℝ) < Cutpoints.edge (hi-400:ℕ))
    (slotFits : slot ≤ count) (before : level (recordedStage slot) ≤ smallScore p)
    (off : offset ≤ 512) (physical : State n A lo slot words)
    (offer : rawOffer words (feeAddress lo (smallScore p) offset) (hi-lo+offset) ≤ ((hi-400)*fee:ℕ)) :
    (p:ℝ)*((Grid.Q:ℝ)/HalfJoint.width n)*HalfJoint.localFee n A p 5793 (2*hi:ℕ) (hi-400:ℕ)/(hi-400:ℕ) ≤ fee := by
  have bound := (recordedStage_le slot).trans slotFits
  have readable := address_fits upper span ((BuchstabTwoCut.score_lt_edge prime).mpr last) off
  have marked q (included : q∈markedAt (recordedStage slot)) := marks_at bound included
  unfold State at physical
  rw [priorAt_zero] at physical
  exact Rebate.quote_of_readable_words lower order (by omega) (by decide) prime roughPrime last before
    (level_bound bound) readable (fun q included => marked q included) physical
    (Rebate.rounded_le_of_raw (by omega) offer)

#print axioms certified
#print axioms hits_le
#print axioms marks_at
#print axioms headSlot_recorded_score
#print axioms address_fits
#print axioms quote
#print axioms states_of_replay

end OppermannP2.HalfTerminalQuadratic.Rebate800Schedule
