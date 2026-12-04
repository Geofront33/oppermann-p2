import OppermannP2.HalfTerminalQuadraticSimpleRebate
import OppermannP2.HalfTerminalQuadraticRebate800FeeRoutes

/-! The ordinary hard sieve and selected marked recipes give a second sound
replay for the same rebate-800 groups. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate800Initial

open Finset LegendreP2 LegendreP2.FiniteSieve HalfJoint
open Rebate800Schedule

set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 45000
attribute [local irreducible] Rebate.advanceOrdinaryTwo

private theorem ordinary_advance {n A lo hi previous j : ℕ} {old : TerminalWords}
    (within : j < count) (nonempty : 0 < (group j).size)
    (order : previous ≤ j) (unchanged : markedAt previous = markedAt j)
    (band : InFiniteScore lo hi n) (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1))
    (prior : Rebate.Sound 400 Grid.Q n A lo (level previous) (decide (previous=0)) (priorAt 0) (markedAt previous) weight old)
    (baseBound : ∀ {d s}, TerminalCell lo (priorAt 0) d s → hardMass Grid.Q n A d (priorAt 0) ≤ hard.pos s) :
    Rebate.Sound 400 Grid.Q n A lo (level (j+1)) false (priorAt 0) (markedAt (j+1)) weight
      (Rebate.advanceOrdinaryTwo 400 old hard (decide (previous=0)) Grid.Q (level previous)
        (level previous-800) (hitCap j) (group j)) := by
  have strict := advance_sound_from within nonempty order unchanged band scope side prior baseBound
  rw [←group_score j] at strict ⊢
  have hardSound {d s : ℕ} (cell : TerminalCell lo (priorAt 0∪markedAt (j+1)) d s) :
      hardMass Grid.Q n A d (priorAt 0∪markedAt (j+1)) ≤ (step Grid.Q terminalHigh (group j) old.hard).pos s ∧
      -hardMass Grid.Q n A d (priorAt 0∪markedAt (j+1)) ≤ (step Grid.Q terminalHigh (group j) old.hard).neg s := by
    have inside : TerminalCell lo (priorAt j∪block j) d s := by
      simpa only [priorAt_union, markedAt_union] using cell
    have prime (p : ℕ) (used : p∈priorAt j) : p.Prime := by
      rw [←markedAt_union j, mem_union, priorAt_zero] at used
      exact used.elim (fun h => (Nat.mem_primesBelow.mp h).2) (fun h => (marks_at within.le h).1)
    have oldBounds {e t : ℕ} (oldCell : TerminalCell lo (priorAt j) e t) :
        hardMass Grid.Q n A e (priorAt j) ≤ old.hard.pos t ∧
          -hardMass Grid.Q n A e (priorAt j) ≤ old.hard.neg t := by
      rw [←markedAt_union j, ←unchanged] at oldCell ⊢
      exact prior.hard oldCell
    simpa only [priorAt_union, markedAt_union] using
      terminal_hard_step_sound (by decide : 0 < Grid.Q) (certified j) (priorAt_disjoint j) prime
        inside old.hard (fun c => oldBounds c)
  have weights (p : ℕ) (used : p∈markedAt (j+1)) : 0 ≤ weight p ∧ weight p ≤ ((group j).score-800:ℕ) := by
    obtain ⟨seen, outside⟩ := mem_sdiff.mp used
    obtain ⟨i, earlier, enters⟩ := enters_before seen outside
    have ordered := level_mono (show i+1 ≤ j+1 by omega)
    rw [weight_on_block (earlier.trans_le (Nat.succ_le_of_lt within)) enters, group_score i, group_score j]
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.sub_le_sub_right ordered 800⟩
  exact Rebate.advanceOrdinaryTwo_sound strict hardSound baseBound weights

noncomputable def ordinaryReplay : ℕ → TerminalWords
  | 0 => initial
  | j+1 =>
    let previous := recordedStage j
    Rebate.advanceOrdinaryTwo 400 (ordinaryReplay previous) hard (decide (previous=0)) Grid.Q
      (level previous) (level previous-800) (hitCap j) (group j)
termination_by j => j
decreasing_by exact (recordedStage_le j).trans_lt (Nat.lt_succ_self j)

theorem ordinaryReplay_sound {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536)
    (band : InFiniteScore lo hi n) (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1))
    {j : ℕ} (within : j ≤ count) : State n A lo j (ordinaryReplay (recordedStage j)) := by
  apply states_of_replay ordinaryReplay ?_ ?_ j within
  · rw [ordinaryReplay.eq_1]
    exact stage0_sound large fits band
  · intro step allowed nonempty before
    rw [ordinaryReplay.eq_2]
    exact ordinary_advance allowed nonempty (recordedStage_le step) (recordedStage_marked step)
      band scope side before (fun cell => (base_bounds large fits band cell).1)

theorem ordinaryReplay_valid : Rebate800FeeData.ValidStates ordinaryReplay := by
  intro n i band A side slot within
  obtain ⟨lower,_,upper,_⟩ := Rebate800Budget.row_bounds i
  have large : 2^60≤n := by
    by_contra! small
    have left := (Nat.pow_le_pow_right (by decide : 0<2) lower).trans band.1
    have right := Nat.pow_le_pow_left (Nat.succ_le_of_lt small) 128
    rw [←pow_mul] at right
    have gap : (2:ℕ)^(60*128)<2^29504 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact (not_lt_of_ge (left.trans right)) gap
  exact ordinaryReplay_sound large (by omega) band upper side within

#print axioms ordinaryReplay_sound
#print axioms ordinaryReplay_valid

end OppermannP2.HalfTerminalQuadratic.Rebate800Initial
