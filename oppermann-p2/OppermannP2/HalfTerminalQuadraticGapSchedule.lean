import OppermannP2.HalfTerminalQuadraticNarrowBank
import OppermannP2.HalfTerminalQuadraticGapSharedStages
import OppermannP2.HalfTerminalQuadraticPackedChain
import OppermannP2.HalfTerminalQuadraticPackedBand

/-! The low, middle and reciprocal-mass groups in the common quadratic replay. -/

namespace OppermannP2.HalfTerminalQuadratic.GapSchedule

open Finset LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.MarkBuckets (bucket)
open LegendreP2.Joint.PrimeSegments (scoreAt)
open private metadata from OppermannP2.HalfTerminalQuadraticNarrowBank

set_option Elab.async false
set_option maxRecDepth 14000

def cutAt (j : ℕ) : ℕ :=
  if j ≤ 608 then 1600+2*j
  else if j ≤ 704 then 2816+4*(j-608)
  else 3200+2*(j-704)

theorem cutAt_mono : Monotone cutAt := by
  intro i j le
  unfold cutAt
  split_ifs <;> omega

theorem cutAt_step (j : ℕ) : cutAt j+2 ≤ cutAt (j+1) := by
  unfold cutAt
  split_ifs <;> omega

theorem cutAt_early (j : ℕ) (inside : j < 608) : cutAt (j+1) ≤ 2816 := by
  unfold cutAt
  rw [ite_eq_left (by omega : j+1 ≤ 608)]
  omega

theorem cutAt_middle (j : ℕ) (first : 608 ≤ j) (last : j ≤ 704) :
    cutAt j=scoreAt (j-608) := by
  unfold cutAt scoreAt
  split_ifs <;> omega

theorem cutAt_late (j : ℕ) (first : 704 ≤ j) : cutAt j=3200+2*(j-704) := by
  unfold cutAt
  split_ifs <;> omega

noncomputable def block (j : ℕ) : Finset ℕ :=
  if j < 704 then bucket (cutAt j) (cutAt (j+1))
  else Cutpoints.block (cutAt j) (cutAt (j+1))

def group (j : ℕ) : Group :=
  if j < 608 then (Greaves.First.cell (cutAt j) (cutAt (j+1))).group
  else if j < 704 then NarrowReplay.middleGroup (j-608)
  else roundGroup 2 (Implicit.group Grid.Q terminalHigh (cutAt j) (cutAt (j+1)))

theorem certified {j : ℕ} (bound : j < 4303) :
    Greaves.GroupCertificate Grid.Q terminalHigh (block j) (group j) 1 := by
  have grows := cutAt_step j
  by_cases early : j < 608
  · simp only [block,group,ite_eq_left early,ite_eq_left (show j < 704 by omega)]
    exact Greaves.First.cell_certificate (by omega) (cutAt_early j early)
  by_cases middle : j < 704
  · simp only [block,group,ite_eq_right early,ite_eq_left middle]
    rw [cutAt_middle j (by omega) middle.le,cutAt_middle (j+1) (by omega) (by omega),
      show j+1-608=j-608+1 by omega]
    exact NarrowReplay.middle_group_certified (by omega)
  · simp only [block,group,ite_eq_right early,ite_eq_right middle]
    apply roundGroup_cert (by decide : 0 < (2:ℕ))
    apply Implicit.certified verified_joint_mass_edge (by decide) _ grows
    rw [cutAt_late j (by omega)]
    omega

theorem group_score {j : ℕ} (bound : j < 4303) :
    (group j).score=BridgeTail.layoutScore (j+1) := by
  by_cases early : j < 608
  · simp only [group,ite_eq_left early]
    change cutAt (j+1)=BridgeTail.layoutScore (j+1)
    unfold cutAt BridgeTail.layoutScore
    simp only [ite_eq_left (show j+1 ≤ 608 by omega),ite_eq_right (show j+1 ≠ 0 by omega)]
  by_cases middle : j < 704
  · simp only [group,ite_eq_right early,ite_eq_left middle]
    have label := (metadata ⟨j-608,by omega⟩).1
    change (NarrowReplay.middleGroup (j-608)).score=scoreAt (j-608+1) at label
    rw [label]
    unfold scoreAt BridgeTail.layoutScore
    simp only [ite_eq_right (show j+1 ≠ 0 by omega),ite_eq_right (show ¬j+1 ≤ 608 by omega),
      ite_eq_left (show j+1 ≤ 704 by omega)]
    omega
  · simp only [group,ite_eq_right early,ite_eq_right middle]
    change Elementary.up (Implicit.label (cutAt (j+1))) 2*2=BridgeTail.layoutScore (j+1)
    have word := cutAt_late (j+1) (by omega)
    have pad : LegendreP2.ImplicitBlock.pad (cutAt (j+1))=1 := by
      unfold LegendreP2.ImplicitBlock.pad
      rw [word]
      omega
    unfold Implicit.label Elementary.up BridgeTail.layoutScore
    rw [pad,word]
    simp only [ite_eq_right (show j+1 ≠ 0 by omega),ite_eq_right (show ¬j+1 ≤ 608 by omega),
      ite_eq_right (show ¬j+1 ≤ 704 by omega)]
    omega

theorem block_card {j : ℕ} (needed : (group j).size*(group j).score ≤ terminalHigh) :
    (block j).card=(group j).size := by
  by_cases early : j < 608
  · simp only [group,block,ite_eq_left early,ite_eq_left (show j < 704 by omega),
      Greaves.First.Descriptor.group,Greaves.First.cell]
    exact (congrArg Prod.fst (Greaves.Bank.numbers_eq (a:=cutAt j) (cutAt_early j early))).symm
  by_cases middle : j < 704
  · simp only [group,block,ite_eq_right early,ite_eq_left middle]
    rw [cutAt_middle j (by omega) middle.le,cutAt_middle (j+1) (by omega) (by omega),
      show j+1-608=j-608+1 by omega]
    exact NarrowReplay.middle_group_size (by omega)
  · simp only [group,ite_eq_right early,ite_eq_right middle] at needed
    let raw := Implicit.group Grid.Q terminalHigh (cutAt j) (cutAt (j+1))
    have positive : 0 < raw.score := by
      change 0 < Implicit.label (cutAt (j+1))
      rw [cutAt_late (j+1) (by omega)]
      unfold Implicit.label
      omega
    have tooLarge : terminalHigh < raw.size*raw.score := by
      change terminalHigh < (terminalHigh/raw.score+1)*raw.score
      rw [Nat.mul_comm (terminalHigh/raw.score+1) raw.score]
      exact Nat.lt_mul_div_succ terminalHigh positive
    exact False.elim (tooLarge.not_ge ((Nat.mul_le_mul_left raw.size (roundGroup_score (by decide) raw)).trans needed))

noncomputable def priorAt (j : ℕ) : Finset ℕ :=
  if j < 704 then Greaves.First.prior (cutAt j) else NarrowReplay.implicitPrimes (cutAt j)

private theorem priorAt_bank {j : ℕ} (within : j ≤ 704) :
    priorAt j=Greaves.First.prior (cutAt j) := by
  by_cases early : j < 704
  · simp only [priorAt,ite_eq_left early]
  · have eq : j=704 := by omega
    subst j
    simpa only [priorAt,ite_eq_right (by decide : ¬704 < 704),show cutAt 704=3200 by decide] using
      NarrowReplay.implicit_bank_start

theorem priorAt_union (j : ℕ) : priorAt j ∪ block j=priorAt (j+1) := by
  by_cases bank : j < 704
  · simp only [block,ite_eq_left bank,priorAt_bank bank.le,priorAt_bank (show j+1 ≤ 704 by omega)]
    exact Greaves.First.prior_union (cutAt_mono (by omega))
  · simp only [block,priorAt,ite_eq_right bank,ite_eq_right (show ¬j+1 < 704 by omega)]
    apply NarrowReplay.implicit_prior_union _ (cutAt_mono (by omega))
    rw [cutAt_late j (by omega)]
    omega

theorem priorAt_disjoint (j : ℕ) : Disjoint (priorAt j) (block j) := by
  by_cases bank : j < 704
  · simp only [block,ite_eq_left bank,priorAt_bank bank.le]
    exact Greaves.First.bucket_disjoint.symm
  · simp only [block,priorAt,ite_eq_right bank]
    apply disjoint_left.mpr
    intro p prior fresh
    have left : p < NarrowReplay.implicitCut (cutAt j)+1 := (Nat.mem_primesBelow.mp prior).1
    have right : NarrowReplay.implicitCut (cutAt j) < p := (mem_Ioc.mp (mem_filter.mp fresh).1).1
    omega

noncomputable def entry (j : ℕ) (saved : PackedStage) : PackedChain.Entry :=
  ⟨group j,block j,saved⟩

theorem entry_input {j : ℕ} {model : PackedChain.Model} {old : PackedChain.Cursor}
    {primes : Finset ℕ} {saved : PackedStage}
    (bound : j < 4303) (primeSet : model.base∪primes=priorAt j)
    (level : old.level ≤ BridgeTail.layoutScore j) (weight : old.weight ≤ BridgeTail.layoutScore j-944)
    (fresh : ∀ p ∈ block j,model.weights p=((group j).score-944:ℕ)) :
    PackedChain.Input model old primes (entry j saved) := by
  have next := group_score bound
  have later : BridgeTail.layoutScore j ≤ BridgeTail.layoutScore (j+1) :=
    BridgeTail.layoutScore_mono (Nat.le_succ j)
  refine ⟨certified bound,?_,?_,?_,?_,block_card,?_,fresh⟩
  · change 2 ∣ (group j).score
    rw [next]
    unfold BridgeTail.layoutScore
    split_ifs <;> omega
  · change Disjoint (model.base∪primes) (block j)
    rw [primeSet]
    exact priorAt_disjoint j
  · exact (level.trans later).trans_eq next.symm
  · change 944 ≤ (group j).score
    rw [next]
    simp only [BridgeTail.layoutScore,ite_eq_right (show j+1 ≠ 0 by omega)]
    split_ifs <;> omega
  · change old.weight ≤ (group j).score-944
    rw [next]
    exact weight.trans (Nat.sub_le_sub_right later _)

theorem priorAt_mono : Monotone priorAt := by
  apply monotone_nat_of_le_succ
  intro j
  rw [←priorAt_union j]
  exact Finset.subset_union_left

theorem block_disjoint {i j : ℕ} (strict : i < j) : Disjoint (block i) (block j) := by
  have inPrior : block i ⊆ priorAt (i+1) := by
    rw [←priorAt_union i]
    exact Finset.subset_union_right
  exact (priorAt_disjoint j).mono_left (inPrior.trans (priorAt_mono strict))

noncomputable def weight (p : ℕ) : ℝ := by
  classical
  exact if h : ∃ i : Fin 4303, p ∈ block i.val then
    ((group (Classical.choose h).val).score-944:ℕ)
  else 0

theorem weight_on_block {i p : ℕ} (bound : i < 4303) (known : p ∈ block i) :
    weight p=((group i).score-944:ℕ) := by
  classical
  have present : ∃ j : Fin 4303,p ∈ block j.val := ⟨⟨i,bound⟩,known⟩
  unfold weight
  rw [dite_eq_left present]
  have chosen := Classical.choose_spec present
  have same : (Classical.choose present).val=i := by
    rcases lt_trichotomy (Classical.choose present).val i with before | equal | later
    · exact False.elim ((Finset.disjoint_left.mp (block_disjoint before)) chosen known)
    · exact equal
    · exact False.elim ((Finset.disjoint_left.mp (block_disjoint later)) known chosen)
  rw [same]

noncomputable def modelAt (n A lower : ℕ) (base : Finset ℕ) (hard : Table) : PackedChain.Model :=
  ⟨n,A,lower,base,weight,hard⟩

noncomputable def entriesFrom (saved : ℕ → PackedStage) (start : ℕ) : ℕ → List PackedChain.Entry
  | 0 => []
  | count+1 => entry start (saved (start+1)) :: entriesFrom saved (start+1) count

attribute [local irreducible] weight group block in
theorem inputs_of_range {n A lower start count : ℕ} {base marked : Finset ℕ} {hard : Table}
    {old : PackedChain.Cursor} {saved : ℕ → PackedStage}
    (stop : start+count ≤ 4303) (primeSet : base∪marked=priorAt start)
    (level : old.level ≤ BridgeTail.layoutScore start)
    (cap : old.weight ≤ BridgeTail.layoutScore start-944) :
    PackedChain.Inputs (modelAt n A lower base hard) old marked (entriesFrom saved start count) := by
  induction count generalizing start marked old with
  | zero => exact trivial
  | succ count ih =>
    have step : start < 4303 := by omega
    have nextScore := group_score step
    have nextPrimes : base∪(marked∪block start)=priorAt (start+1) := by
      rw [←Finset.union_assoc,primeSet,priorAt_union]
    have fresh (p : ℕ) (hp : p ∈ block start) :
        (modelAt n A lower base hard).weights p=((group start).score-944:ℕ) := by
      change weight p=((group start).score-944:ℕ)
      exact weight_on_block (i:=start) (p:=p) step hp
    have input := entry_input (model:=modelAt n A lower base hard) (old:=old) (primes:=marked)
      (saved:=saved (start+1)) step primeSet level cap fresh
    have nextCap : (entry start (saved (start+1))).cursor.weight ≤ BridgeTail.layoutScore (start+1)-944 :=
      le_of_eq (congrArg (fun score => score-944) nextScore)
    exact ⟨input,ih (by omega) nextPrimes (le_of_eq nextScore) nextCap⟩

theorem checked_metadata {expected actual : Group}
    (checked : checkGroup terminalHigh expected actual=true) :
    expected.score=actual.score ∧ expected.size=actual.size :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp checked).1

noncomputable def frozenEntry (cache : ℕ → Group) (saved : ℕ → PackedStage) (j : ℕ) : PackedChain.Entry :=
  ⟨cache j,block j,saved (j+1)⟩

noncomputable def frozenEntriesFrom (cache : ℕ → Group) (saved : ℕ → PackedStage)
    (start : ℕ) : ℕ → List PackedChain.Entry
  | 0 => []
  | count+1 => frozenEntry cache saved start :: frozenEntriesFrom cache saved (start+1) count

private theorem frozen_input {model : PackedChain.Model} {old : PackedChain.Cursor} {marked : Finset ℕ}
    {cache : ℕ → Group} {saved : ℕ → PackedStage} {j : ℕ}
    (original : PackedChain.Input model old marked (entry j (saved (j+1))))
    (accepted : checkGroup terminalHigh (group j) (cache j)=true) :
    PackedChain.Input model old marked (frozenEntry cache saved j) := by
  obtain ⟨score,size⟩ := checked_metadata accepted
  refine ⟨freezeGroup_cert original.cert accepted,?_,original.disjoint,?_,?_,?_,?_,?_⟩
  · change 2 ∣ (cache j).score
    rw [←score]
    exact original.parity
  · exact original.ordered.trans_eq score
  · exact original.rebate.trans_eq score
  · intro fits
    change (cache j).size*(cache j).score ≤ terminalHigh at fits
    rw [←size,←score] at fits
    exact (original.complete fits).trans size
  · change old.weight ≤ (cache j).score-944
    rw [←score]
    exact original.previous_le
  · intro p member
    change model.weights p=((cache j).score-944:ℕ)
    rw [←score]
    exact original.mark p member

attribute [local irreducible] weight group block in
theorem inputs_of_frozen_range {n A lower start count : ℕ} {base marked : Finset ℕ} {hard : Table}
    {old : PackedChain.Cursor} {saved : ℕ → PackedStage} {cache : ℕ → Group}
    (stop : start+count ≤ 4303) (primeSet : base∪marked=priorAt start)
    (level : old.level ≤ BridgeTail.layoutScore start) (cap : old.weight ≤ BridgeTail.layoutScore start-944)
    (accepted : ∀ j, start ≤ j → j < start+count → checkGroup terminalHigh (group j) (cache j)=true) :
    PackedChain.Inputs (modelAt n A lower base hard) old marked (frozenEntriesFrom cache saved start count) := by
  induction count generalizing start marked old with
  | zero => exact trivial
  | succ count ih =>
    have step : start < 4303 := by omega
    have valid := accepted start le_rfl (by omega)
    have nextScore := (checked_metadata valid).1.symm.trans (group_score step)
    have nextPrimes : base∪(marked∪block start)=priorAt (start+1) := by
      rw [←Finset.union_assoc,primeSet,priorAt_union]
    have fresh (p : ℕ) (hp : p ∈ block start) :
        (modelAt n A lower base hard).weights p=((group start).score-944:ℕ) := by
      change weight p=((group start).score-944:ℕ)
      exact weight_on_block (i:=start) (p:=p) step hp
    have original := entry_input (model:=modelAt n A lower base hard) (old:=old) (primes:=marked)
      (saved:=saved (start+1)) step primeSet level cap fresh
    have nextCap : (frozenEntry cache saved start).cursor.weight ≤ BridgeTail.layoutScore (start+1)-944 :=
      le_of_eq (congrArg (fun score => score-944) nextScore)
    exact ⟨frozen_input original valid,ih (by omega) nextPrimes (le_of_eq nextScore) nextCap
      (fun j first last => accepted j (by omega) (by omega))⟩

theorem enters_before {j p : ℕ} (prime : p ∈ priorAt j) (new : p ∉ priorAt 0) :
    ∃ i < j, p ∈ block i := by
  induction j with
  | zero => exact (new prime).elim
  | succ j ih =>
    rw [←priorAt_union j] at prime
    rcases Finset.mem_union.mp prime with earlier | entered
    · obtain ⟨i,inside,member⟩ := ih earlier
      exact ⟨i,by omega,member⟩
    · exact ⟨j,by omega,entered⟩

theorem weight_in_prior {j p : ℕ} (bound : j ≤ 4303)
    (prime : p ∈ priorAt j) (new : p ∉ priorAt 0) :
    0 ≤ weight p ∧ weight p ≤ (BridgeTail.layoutScore j-944:ℕ) := by
  obtain ⟨i,indicator,member⟩ := enters_before prime new
  have valid : i < 4303 := by omega
  rw [weight_on_block valid member,group_score valid]
  exact ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (Nat.sub_le_sub_right (BridgeTail.layoutScore_mono indicator) _)⟩

theorem eligible_level_bound {score slack v : ℕ} (i : Fin 327) (budget : slack ≤ 7440)
    (eligible : prefixEligible (Gap.rowLo i) score slack v) : v ≤ 9562 := by
  have lastRow := i.isLt
  unfold Gap.rowLo prefixEligible at eligible
  omega

theorem eligible_stage_bound {score slack j : ℕ} (i : Fin 327) (budget : slack ≤ 7440)
    (eligible : prefixEligible (Gap.rowLo i) score slack (BridgeTail.layoutScore j)) : j ≤ 3884 := by
  by_contra gone
  have later : 3885 ≤ j := by omega
  have tooHigh : 9564 ≤ BridgeTail.layoutScore j :=
    (show 9564=BridgeTail.layoutScore 3885 by decide).trans_le (BridgeTail.layoutScore_mono later)
  have maximum := eligible_level_bound i budget eligible
  omega

theorem prior_after_range (cache : ℕ → Group) (saved : ℕ → PackedStage) {base marked : Finset ℕ}
    {start count : ℕ} (primeSet : base∪marked=priorAt start) :
    base∪((frozenEntriesFrom cache saved start count).foldl (fun primes next => primes∪next.block) marked)=
      priorAt (start+count) := by
  induction count generalizing start marked with
  | zero => simpa only [frozenEntriesFrom,List.foldl_nil,Nat.add_zero] using primeSet
  | succ count ih =>
    have next : base∪(marked∪block start)=priorAt (start+1) := by
      rw [←Finset.union_assoc,primeSet,priorAt_union]
    simpa only [frozenEntriesFrom,List.foldl_cons,frozenEntry,Nat.add_assoc,Nat.add_comm 1 count] using ih next

theorem excludes_base_after_range (cache : ℕ → Group) (saved : ℕ → PackedStage)
    {p start count : ℕ} {marked : Finset ℕ} (basePrime : p ∈ priorAt 0) (new : p ∉ marked) :
    p ∉ (frozenEntriesFrom cache saved start count).foldl (fun primes next => primes∪next.block) marked := by
  induction count generalizing start marked with
  | zero => exact new
  | succ count ih =>
    have notBlock : p ∉ block start := fun hp =>
      (Finset.disjoint_left.mp (priorAt_disjoint start)) (priorAt_mono (Nat.zero_le start) basePrime) hp
    exact ih (by simp only [Finset.mem_union,not_or]; exact ⟨new,notBlock⟩)

#print axioms certified
#print axioms group_score
#print axioms block_card
#print axioms priorAt_union
#print axioms priorAt_disjoint
#print axioms entry_input
#print axioms weight_on_block
#print axioms inputs_of_range
#print axioms inputs_of_frozen_range
#print axioms weight_in_prior
#print axioms prior_after_range
#print axioms excludes_base_after_range
#print axioms eligible_stage_bound

end OppermannP2.HalfTerminalQuadratic.GapSchedule
