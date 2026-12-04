import OppermannP2.HalfTerminalQuadraticRebate800SparseReplay
import OppermannP2.HalfTerminalQuadraticHardPagesData

/-! The verified hard table initializes the rebate-800 schedule. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate800Initial

open LegendreP2 LegendreP2.FiniteSieve
open Rebate800Schedule (count group level markedAt priorAt priorAt_zero recordedStage State weight)

set_option Elab.async false
set_option maxHeartbeats 0

noncomputable section

noncomputable def hard : Table := HardReplay.cachedPages.table

noncomputable def initial : TerminalWords := Rebate.seed 400 hard

theorem base_bounds {n A lo hi d s : ℕ} (large : 2^60 ≤ n) (fits : lo≤33536)
    (band : InFiniteScore lo hi n) (cell : TerminalCell lo (priorAt 0) d s) :
    HalfJoint.hardMass Grid.Q n A d (priorAt 0) ≤ hard.pos s ∧
      -HalfJoint.hardMass Grid.Q n A d (priorAt 0) ≤ hard.neg s := by
  rw [priorAt_zero] at cell ⊢
  exact HardReplay.cached_hard HardReplay.pages_checked large fits band cell

theorem stage0_sound {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo≤33536)
    (band : InFiniteScore lo hi n) : State n A lo 0 initial := by
  have first : recordedStage 0=0 := Nat.eq_zero_of_le_zero (Rebate800Schedule.recordedStage_le 0)
  have empty : markedAt 0=∅ := Finset.sdiff_self _
  unfold State
  rw [first,empty,show level 0=0 by rfl]
  exact Rebate.seed_sound weight hard (fun cell => base_bounds large fits band cell)

/-- The local arithmetic recurrence, using the most recent nonempty stage as input. -/
noncomputable def replay : ℕ → TerminalWords
  | 0 => initial
  | j+1 =>
    let previous := recordedStage j
    Rebate800SparseReplay.stageWords (replay previous) hard previous j
termination_by j => j
decreasing_by exact (Rebate800Schedule.recordedStage_le j).trans_lt (Nat.lt_succ_self j)

theorem replay_sound {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo≤33536)
    (band : InFiniteScore lo hi n) (scope : hi≤31296) (side : A=n^2 ∨ A=n*(n+1))
    {j : ℕ} (within : j≤count) : State n A lo j (replay (recordedStage j)) := by
  apply Rebate800Schedule.states_of_replay replay ?_ ?_ j within
  · rw [replay.eq_1]
    exact stage0_sound large fits band
  · intro step allowed nonempty before
    rw [replay.eq_2]
    have advanced := Rebate800Schedule.advance_sound_from allowed nonempty
      (Rebate800Schedule.recordedStage_le step) (Rebate800Schedule.recordedStage_marked step)
      band scope side before (fun cell => (base_bounds large fits band cell).1)
    rw [←Rebate800Schedule.group_score step] at advanced ⊢
    exact Rebate.advanceLocal_sound advanced

#print axioms stage0_sound
#print axioms replay_sound

end
end OppermannP2.HalfTerminalQuadratic.Rebate800Initial
