import OppermannP2.HalfTerminalQuadraticPackedUnitSuffixSchedule
import OppermannP2.HalfTerminalQuadraticStateWindow
import OppermannP2.HalfTerminalQuadraticStepCheck

/-! Replay a stage only at its selected addresses, using a checked predecessor closure. -/

namespace OppermannP2.HalfTerminalQuadratic.SparseReplay

open LegendreP2 LegendreP2.FiniteSieve
open CompressedSchedule (group count level priorAt markedAt weight hitCap certified group_score
  priorAt_zero advance_sound_from)
open PackedUnitSuffixSound (schedule_inputs)
open private checkChosenStepAt_sound from OppermannP2.HalfTerminalQuadraticStepCheck

set_option Elab.async false
set_option maxRecDepth 12000

def checkClosure (before saved : List ℕ) (g : Group) : Bool :=
  saved.all fun s => (List.range (max 2 g.size+1)).all fun j =>
    let target := s+j*g.score
    decide (target ≤ terminalHigh → target ∈ before)

theorem closure_of_check {before saved : List ℕ} {g : Group} {s : ℕ}
    (checked : checkClosure before saved g=true) (used : s∈saved) :
    TerminalWords.SameOn.Covers (fun address => address∈before) s g := by
  intro j bounded live
  unfold checkClosure at checked
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked s used) j
    (List.mem_range.mpr (Nat.lt_succ_of_le bounded))) live

def checkStage (before saved : TerminalWords) (base : Table) (previous j : ℕ)
    (slots : List ℕ) (choice : ℕ → ℕ) : Bool :=
  slots.all fun s => checkChosenStepAt before saved base false Grid.Q (level previous)
    (level previous-944) (hitCap j) (group j) s (choice s)

private theorem advance_agrees {a b : TerminalWords} {selected : ℕ → Prop} {s : ℕ} {g : Group}
    (same : a.SameOn b selected) (reads : TerminalWords.SameOn.Covers selected s g)
    (live : s≤terminalHigh) (positive : 0<g.score) (base : Table) (Q level previousWeight M : ℕ) :
    (a.advanceLocal base false Q level previousWeight M g).SameOn
      (b.advanceLocal base false Q level previousWeight M g) (·=s) := by
  have hard := same.hard_eq reads live positive Q M
  have left := terminalHardAfter_at (Q:=Q) (M:=M) g a.hard live
  have right := terminalHardAfter_at (Q:=Q) (M:=M) g b.hard live
  constructor
  · intro x atAddress
    subst x
    exact left.1.symm.trans (hard.1.trans right.1)
  · intro x atAddress
    subst x
    exact left.2.symm.trans (hard.2.trans right.2)
  · intro x atAddress m up
    subst x
    exact (a.advance_mark_local base false up Q level previousWeight M g live m).symm.trans
      ((same.marked_eq reads live positive base false up Q level previousWeight M m).trans
        (b.advance_mark_local base false up Q level previousWeight M g live m))

theorem stage_sound {n A lo hi previous j : ℕ} {old before saved : TerminalWords}
    {source target : List ℕ} {choice : ℕ → ℕ} {base : Table}
    (within : j<count) (positive : 0<previous) (nonempty : 0<(group j).size)
    (order : previous≤j) (unchanged : markedAt previous=markedAt j)
    (prior : old.Sound Grid.Q n A lo (level previous) false (priorAt 0) (markedAt previous) weight)
    (same : old.SameOn before (fun s => s∈source))
    (closure : checkClosure source target (group j)=true)
    (checked : checkStage before saved base previous j target choice=true)
    (large : 2^60≤n) (fits : lo≤33536) (band : InFiniteScore lo hi n) (scope : hi≤31552)
    (side : A=n^2 ∨ A=n*(n+1))
    (baseBound : ∀ {d s}, TerminalCell lo (priorAt 0) d s → HalfJoint.hardMass Grid.Q n A d (priorAt 0) ≤ base.pos s) :
    ∃ next : TerminalWords,next.Sound Grid.Q n A lo (level (j+1)) false (priorAt 0) (markedAt (j+1)) weight ∧
      next.SameOn saved (fun s => s∈target) := by
  have initial : decide (previous=0)=false := decide_eq_false (Nat.ne_of_gt positive)
  have physical := advance_sound_from within nonempty order unchanged band scope side
    (show old.Sound Grid.Q n A lo (level previous) (decide (previous=0)) (priorAt 0) (markedAt previous) weight
      from initial.symm ▸ prior) (fun cell => baseBound cell)
  rw [initial,←group_score j] at physical
  obtain ⟨_,_,cap⟩ := schedule_inputs within positive nonempty order unchanged prior large fits band scope side
  let next := selectedFill base saved (fun s => s∈target) ((group j).score-944)
  refine ⟨next,?_,⟨?_,?_,?_⟩⟩
  · rw [←group_score j]
    apply physical.transfer_selected (select:=fun s => s∈target) _ cap (fun cell => baseBound cell)
    intro s live used
    have atAddress := advance_agrees same (closure_of_check closure used) live (certified j).score_pos
      base Grid.Q (level previous) (level previous-944) (hitCap j)
    have numeric := covers_of_checked_step (checkChosenStepAt_sound (List.all_eq_true.mp checked s used))
    obtain ⟨pos,neg,mark⟩ := numeric
    refine ⟨(le_of_eq (atAddress.pos s rfl)).trans pos,(le_of_eq (atAddress.neg s rfl)).trans neg,?_⟩
    intro m reachable
    obtain ⟨upper,lower⟩ := mark m reachable
    exact ⟨(le_of_eq (atAddress.mark s rfl m true)).trans upper,
      (le_of_eq (atAddress.mark s rfl m false)).trans lower⟩
  · intro s used
    simp only [next,selectedFill,ite_eq_left used]
  · intro s used
    simp only [next,selectedFill,ite_eq_left used]
  · intro s used m up
    simp only [next,selectedFill,ite_eq_left used]

#print axioms closure_of_check
#print axioms stage_sound

end OppermannP2.HalfTerminalQuadratic.SparseReplay
