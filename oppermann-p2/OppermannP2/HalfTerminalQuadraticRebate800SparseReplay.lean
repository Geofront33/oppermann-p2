import OppermannP2.HalfTerminalQuadraticRebatedAddressSupport
import OppermannP2.HalfTerminalQuadraticSparseCheck

/-! Sparse rebate-800 replay with checked predecessor addresses and directed outputs. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate800SparseReplay

open LegendreP2 LegendreP2.FiniteSieve HalfJoint
open Rebate800Schedule (count group group_score level hitCap priorAt markedAt weight advance_sound_from)

set_option Elab.async false
set_option maxRecDepth 40000

def stageWords (before : TerminalWords) (base : Table) (previous j : ℕ) : TerminalWords :=
  Rebate.advanceLocal 400 before base (decide (previous=0)) Grid.Q (level previous) (level previous-800) (hitCap j) (group j)

def checkStage (before saved : TerminalWords) (base : Table) (previous j : ℕ) (slots : List ℕ) : Bool :=
  slots.all fun s => decide (CoversAt (stageWords before base previous j) saved false (group j).score s)

def checkMaskedClosure (mask : ℕ) (target : List ℕ) (g : Group) : Bool :=
  target.all fun s => (List.range (max 2 g.size+1)).all fun j =>
    let address := s+j*g.score
    if address ≤ terminalHigh then mask.testBit address else true

theorem closure_of_masked {mask : ℕ} {source target : List ℕ} {g : Group}
    (stored : mask=slotMask source) (checked : checkMaskedClosure mask target g=true) :
    SparseReplay.checkClosure source target g=true := by
  unfold SparseReplay.checkClosure
  apply List.all_eq_true.mpr
  intro s used
  unfold checkMaskedClosure at checked
  apply List.all_eq_true.mpr
  intro j fits
  apply decide_eq_true
  intro live
  have bit := List.all_eq_true.mp (List.all_eq_true.mp checked s used) j fits
  simp only [ite_eq_left live,stored,slotMask_member] at bit
  exact bit

/-- Transfer checked sparse words from any recorded stage, including the hard seed. -/
theorem stage_sound_from {n A lo hi previous j : ℕ} {old before saved : TerminalWords}
    {source target : List ℕ} {base : Table}
    (within : j ≤ count-1) (nonempty : 0 < (group j).size)
    (order : previous ≤ j) (unchanged : markedAt previous=markedAt j)
    (prior : Rebate.Sound 400 Grid.Q n A lo (level previous) (decide (previous=0)) (priorAt 0) (markedAt previous) weight old)
    (same : old.SameOn before (fun s => s∈source))
    (closure : SparseReplay.checkClosure source target (group j)=true)
    (checked : checkStage before saved base previous j target=true)
    (band : InFiniteScore lo hi n) (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1))
    (baseBound : ∀ {d s}, TerminalCell lo (priorAt 0) d s → hardMass Grid.Q n A d (priorAt 0) ≤ base.pos s) :
    ∃ next : TerminalWords,Rebate.Sound 400 Grid.Q n A lo (level (j+1)) false (priorAt 0) (markedAt (j+1)) weight next ∧
      next.SameOn saved (fun s => s∈target) := by
  have earlier : j < count := by unfold count at *; omega
  have physical := advance_sound_from earlier nonempty order unchanged band scope side
    prior (fun cell => baseBound cell)
  rw [←group_score j] at physical
  have localProof : Rebate.Sound 400 Grid.Q n A lo (group j).score false (priorAt 0) (markedAt (j+1)) weight
      (stageWords old base previous j) := Rebate.advanceLocal_sound physical
  have cap (p : ℕ) (used : p∈markedAt (j+1)) : 0≤weight p ∧ weight p≤((group j).score-800:ℕ) := by
    obtain ⟨seen,notBase⟩ := Finset.mem_sdiff.mp used
    obtain ⟨i,entered,inGroup⟩ := Rebate800Schedule.enters_before seen notBase
    have ordered := Rebate800Schedule.level_mono (show i+1 ≤ j+1 by omega)
    rw [Rebate800Schedule.weight_on_block (by omega : i<count) inGroup,group_score i,group_score j]
    exact ⟨Nat.cast_nonneg _,by exact_mod_cast Nat.sub_le_sub_right ordered 800⟩
  let next := Rebate.selectedFill 400 base saved (fun s => s∈target) ((group j).score-800)
  refine ⟨next,?_,⟨?_,?_,?_⟩⟩
  · rw [←group_score j]
    apply Rebate.transfer_selected localProof _ cap (fun cell => baseBound cell)
    intro s live used
    have agree := Rebate.agreement_advanceLocal_at 400 same (SparseReplay.closure_of_check closure used) live
      (Rebate800Schedule.certified j).score_pos base (decide (previous=0)) Grid.Q
      (level previous) (level previous-800) (hitCap j)
    have numeric := of_decide_eq_true (List.all_eq_true.mp checked s used)
    change CoversAt (stageWords before base previous j) saved false (group j).score s at numeric
    obtain ⟨pos,neg,marked⟩ := numeric
    have stageMatches : (stageWords old base previous j).SameOn (stageWords before base previous j) (·=s) :=
      by simpa only [stageWords] using agree
    refine ⟨(le_of_eq (stageMatches.pos s rfl)).trans pos,(le_of_eq (stageMatches.neg s rfl)).trans neg,?_⟩
    intro m active
    obtain ⟨up,down⟩ := marked m active
    exact ⟨(le_of_eq (stageMatches.mark s rfl m true)).trans up,
      (le_of_eq (stageMatches.mark s rfl m false)).trans down⟩
  · intro s used
    simp only [next,Rebate.selectedFill,ite_eq_left used]
  · intro s used
    simp only [next,Rebate.selectedFill,ite_eq_left used]
  · intro s used m up
    simp only [next,Rebate.selectedFill,ite_eq_left used]

theorem stage_sound {n A lo hi previous j : ℕ} {old before saved : TerminalWords}
    {source target : List ℕ} {base : Table}
    (within : j ≤ count-1) (nonempty : 0 < (group j).size) (previousPositive : 0 < previous)
    (order : previous ≤ j) (unchanged : markedAt previous=markedAt j)
    (prior : Rebate.Sound 400 Grid.Q n A lo (level previous) false (priorAt 0) (markedAt previous) weight old)
    (same : old.SameOn before (fun s => s∈source))
    (closure : SparseReplay.checkClosure source target (group j)=true)
    (checked : checkStage before saved base previous j target=true)
    (band : InFiniteScore lo hi n) (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1))
    (baseBound : ∀ {d s},TerminalCell lo (priorAt 0) d s → hardMass Grid.Q n A d (priorAt 0) ≤ base.pos s) :
    ∃ next : TerminalWords,Rebate.Sound 400 Grid.Q n A lo (level (j+1)) false (priorAt 0) (markedAt (j+1)) weight next ∧
      next.SameOn saved (fun s => s∈target) :=
  stage_sound_from within nonempty order unchanged
    ((decide_eq_false (Nat.ne_of_gt previousPositive)).symm ▸ prior) same closure checked band scope side baseBound

#print axioms stage_sound_from
#print axioms stage_sound

end OppermannP2.HalfTerminalQuadratic.Rebate800SparseReplay
