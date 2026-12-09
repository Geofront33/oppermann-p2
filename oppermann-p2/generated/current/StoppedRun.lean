import MonotonePacked
import AffineControlGeneration

/-! Check a block from its two ends. The ordinary columns, residual masks,
carry and marked words within the block are derived by the Lean kernel. -/

namespace OppermannP2.CoupledLattice.Packed

open LegendreP2 FiniteSieve Simd.Cache
open HalfTerminalQuadratic Shared HardColumns
open HalfTerminalFive.RefinedImplicit (layoutGroup layout_group_score)
open CoupledSingleton Route
open private next_level stage_le from OppermannP2.HalfTerminalSharedRestart

structure State where
  hard : FiniteSieve.Packed.Pair
  mark : Words
  carry : ℕ

def State.frame (state : State) : Frame := frameOf (hardWords state.hard) state.mark state.carry

def stageCap (i : ℕ) : ℕ := Restart.level 128 i-800

private theorem stageCap_mono (i : ℕ) : stageCap i ≤ stageCap (i+1) := by
  unfold stageCap
  rw [next_level]
  exact Nat.sub_le_sub_right (stage_le 128 i) 800

private theorem layout_score_pos (i : ℕ) : 0<(layoutGroup (128+i)).score := by
  rw [layout_group_score]
  exact (by decide : 0<HalfTerminalFive.Layout.level 0).trans_le
    (HalfTerminalFive.Layout.level_mono (Nat.zero_le _))

def seedState (ordinary : FiniteSieve.Packed.Pair) : Option State := do
  let controls ← formControls 33138 0 0 (layoutGroup 128).score
  let sparse := projectHard 0 (hardWords ordinary)
  let up ← linear (make latticeLength) sparse controls.nextUp
  let neg ← linear (make latticeLength) sparse controls.nextNeg
  return ⟨ordinary,⟨up,neg⟩,0⟩

theorem seedState_refines {ordinary : FiniteSieve.Packed.Pair} {seed : State}
    (checked : seedState ordinary = some seed) :
    Refines (Frame.seed (table ordinary) Route.center) seed.frame := by
  simp only [seedState, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at checked
  obtain ⟨masks, formed, up, upper, neg, lower, rfl⟩ := checked
  change Refines (Frame.seed (denseTable (hardWords ordinary)) Route.center)
    (frameOf (hardWords ordinary) ⟨up,neg⟩ 0)
  refine seed_frame_refines upper lower ?_
  intro i live
  have certificate := validCoefficients_of_formed (layout_score_pos 0) formed i live
  refine ⟨?_, certificate.negative⟩
  change CoefficientAt i masks.nextUp (anchor (33138:ℤ) (latticeAddress i))
  have upper := certificate.upper
  change CoefficientAt i masks.nextUp (anchor (33138:ℤ) (latticeAddress i)-0) at upper
  rw [sub_zero] at upper
  exact upper

def advanceState (i : ℕ) (prior : State) : Option State := do
  let g := layoutGroup (128+i)
  let hard ← HardColumns.update (128+i) prior.hard
  let carry ← capStep (terminalHigh+1) (make (terminalHigh+1)) prior.carry
    (stageCap (i+1)-stageCap i) prior.hard.a
  let controls ← formControls 33138 (stageCap i) (stageCap (i+1)) g.score
  let mark ← Packed.stoppedStep i
    (actualInput g prior.carry carry (hardWords prior.hard) (hardWords hard) (controlOnly controls)) prior.mark
  return ⟨hard,mark,carry⟩

theorem advanceState_refines {i : ℕ} {prior after : State} (checked : advanceState i prior = some after) :
    Refines (Route.stoppedStep i prior.frame) after.frame := by
  simp only [advanceState, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at checked
  obtain ⟨hard, hardGood, carry, carryGood, controls, controlsGood, mark, markGood, rfl⟩ := checked
  have gap : ((stageCap (i+1)-stageCap i:ℕ):ℤ) = Route.cap (i+1)-Route.cap i := by
    rw [Int.natCast_sub (stageCap_mono i)]
    rfl
  exact actual_stopped_stage_refines hardGood gap carryGood
    (validCoefficients_of_formed (layout_score_pos i) controlsGood) markGood

def stoppedRun (start : ℕ) (seed : State) : ℕ → Option State
  | 0 => some seed
  | n+1 => (stoppedRun start seed n).bind (advanceState (start+n))

theorem stoppedRun_add (start : ℕ) (seed : State) (m n : ℕ) :
    stoppedRun start seed (m+n) = (stoppedRun start seed m).bind (fun middle => stoppedRun (start+m) middle n) := by
  induction n with
  | zero => cases stoppedRun start seed m <;> simp [stoppedRun]
  | succ n ih =>
    rw [Nat.add_succ, stoppedRun, ih]
    cases stoppedRun start seed m <;> simp [stoppedRun, Nat.add_assoc]

theorem stoppedRun_join {start m n : ℕ} {seed middle endState : State}
    (first : stoppedRun start seed m = some middle) (second : stoppedRun (start+m) middle n = some endState) :
    stoppedRun start seed (m+n) = some endState := by
  rw [stoppedRun_add,first]
  exact second

private theorem stoppedRun_prefix {start m n : ℕ} {seed endState : State} (before : m≤n)
    (checked : stoppedRun start seed n = some endState) : ∃ value, stoppedRun start seed m = some value := by
  obtain ⟨tail,rfl⟩ := Nat.exists_eq_add_of_le before
  rw [stoppedRun_add] at checked
  obtain ⟨middle, success, _⟩ := Option.bind_eq_some_iff.mp checked
  exact ⟨middle, success⟩

def atStopped (start : ℕ) (seed : State) (i : ℕ) : State := (stoppedRun start seed i).getD seed

theorem atStopped_eq {start n : ℕ} {seed endState : State}
    (checked : stoppedRun start seed n = some endState) : atStopped start seed n = endState := by
  simp only [atStopped, checked, Option.getD_some]

theorem stoppedRun_step {start n i : ℕ} {seed endState : State} (before : i<n)
    (checked : stoppedRun start seed n = some endState) :
    Refines (Route.stoppedStep (start+i) (atStopped start seed i).frame) (atStopped start seed (i+1)).frame := by
  obtain ⟨prior, priorGood⟩ := stoppedRun_prefix before.le checked
  obtain ⟨after, afterGood⟩ := stoppedRun_prefix (Nat.succ_le_of_lt before) checked
  have transition := afterGood
  rw [stoppedRun, priorGood] at transition
  have good : advanceState (start+i) prior = some after := transition
  simpa only [atStopped, priorGood, afterGood, Option.getD_some] using advanceState_refines good

theorem stoppedReplay_of_run {seed : State} {initial : Table} {n : ℕ} {endState : State}
    (initialChecked : Refines (Frame.seed initial center) seed.frame)
    (checked : stoppedRun 0 seed n = some endState) :
    StoppedReplay initial (fun i => (atStopped 0 seed i).frame) n := by
  refine ⟨initialChecked, ?_⟩
  intro i before
  simpa only [Nat.zero_add] using stoppedRun_step before checked

#print axioms advanceState_refines
#print axioms stoppedReplay_of_run
#print axioms seedState_refines

end OppermannP2.CoupledLattice.Packed
