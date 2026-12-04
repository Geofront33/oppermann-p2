import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryStage1Data
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryHard
import OppermannP2.HalfTerminalQuadraticPackedUnitMarkZero1601

/-! The first ordinary-hard stage has all four marked residuals checked on both signs. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage1

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint (linear)
open LegendreP2.Joint.Packed (view)
open LegendreP2.Joint.Terminal.Machine (coords)
open LegendreP2.FiniteSieve.SimdWords (digit)
open PackedProgram (slot)
open PackedUnitTruncation.Stage1601 (count)
open Rebate800OrdinaryStage1Data
open Rebate800Initial (initial ordinaryReplay ordinaryReplay_sound)
open Rebate800FirstLower (seedExpr seedExpr_at)
open OrdinaryPackedRuns (Inputs evaluate next checkColumn marks_of_columns)
open private baseRegs from OppermannP2.HalfTerminalQuadraticPackedUnitCandidate1601
open private eval_view from OppermannP2.HalfTerminalQuadraticRebate800FirstLower

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

def context : RebatedPackedRuns.Context :=
  ⟨400,true,Rebate800Schedule.level 0,Rebate800Schedule.level 0-800,Rebate800Schedule.hitCap 0,
    Rebate800Schedule.group 0,initial,Rebate800Initial.hard⟩

private theorem level_one : Rebate800Schedule.level 1 = 1601 := by decide +kernel
private theorem recorded_zero : Rebate800Schedule.recordedStage 0 = 0 :=
  Nat.eq_zero_of_le_zero (Rebate800Schedule.recordedStage_le 0)
private theorem recorded_one : Rebate800Schedule.recordedStage 1 = 1 := by decide +kernel

theorem reference : ordinaryReplay 1 = next context := by
  simpa only [recorded_zero,ordinaryReplay.eq_1,decide_true,next,context] using ordinaryReplay.eq_2 0

run_cmd Lean.logInfo "Ordinary stage 1 reference checked"

private theorem seed_base {s : ℕ} (live : s ≤ terminalHigh) :
    (digit (baseRegs 0) s : ℤ) = Rebate800Initial.hard.pos s ∧
      -(digit (baseRegs 1) s : ℤ) = Rebate800Initial.hard.neg s := by
  have read := HardReplay.page_read HardReplay.pages_checked live
  exact ⟨read.1.symm,read.2.symm⟩

local macro "checkSeed " m:num up:term : tactic =>
  `(tactic| exact checkRebate800Lower% "ordinary first seed" (some (seedWords $m $up)))

private theorem seed_evaluated {m : ℕ} (small : m < 8) (up : Bool) :
    evaluate count baseRegs (seedExpr 400 m up) = some (seedWords m up) := by
  interval_cases m <;> cases up
  · checkSeed 0 false
  · checkSeed 0 true
  · checkSeed 1 false
  · checkSeed 1 true
  · checkSeed 2 false
  · checkSeed 2 true
  · checkSeed 3 false
  · checkSeed 3 true
  · checkSeed 4 false
  · checkSeed 4 true
  · checkSeed 5 false
  · checkSeed 5 true
  · checkSeed 6 false
  · checkSeed 6 true
  · checkSeed 7 false
  · checkSeed 7 true

run_cmd Lean.logInfo "Ordinary stage 1 seed columns checked"

private theorem seed_child {s m : ℕ} (live : s ≤ terminalHigh) (up : Bool) :
    context.read m s up = initial.marks m s up := by
  by_cases small : m < 4
  · simp [RebatedPackedRuns.Context.read,context,Rebate.childAt,small]
  have inputNonneg : 0 ≤ Rebate.residual 400 s 3 := by
    unfold Rebate.residual terminalHigh at *
    omega
  have residualOrder : Rebate.residual 400 s 3 ≤ Rebate.residual 400 s m := by
    unfold Rebate.residual
    omega
  have drift : 0 ≤ Rebate.residual 400 s m - Rebate.residual 400 s 3 := by omega
  have residualNonneg : 0 ≤ Rebate.residual 400 s m := inputNonneg.trans residualOrder
  have linear_neg (x : ℤ) (nonnegative : 0 ≤ x) :
      linear (-x) (Rebate800Initial.hard.pos s) (Rebate800Initial.hard.neg s) =
        x*Rebate800Initial.hard.neg s := by
    by_cases zero : x=0
    · simp [zero,linear]
    · unfold linear
      rw [ite_eq_right (by omega : ¬0 ≤ -x),neg_neg]
  cases up
  · simp only [RebatedPackedRuns.Context.read,context,Rebate.childAt,ite_eq_right small,initial,Rebate.seed,
      Bool.false_eq_true, false_and,ite_false,linear_neg _ inputNonneg,linear_neg _ residualNonneg,linear_neg _ drift]
    ring
  · simp only [RebatedPackedRuns.Context.read,context,Rebate.childAt,ite_eq_right small,initial,Rebate.seed,
      Bool.true_eq_false,and_false,ite_true,ite_false,linear,ite_eq_left inputNonneg,
      ite_eq_left residualNonneg,ite_eq_left drift]
    ring

private def registers (c : ℕ) : ℕ :=
  if c=0 then baseRegs 0 else if c=1 then baseRegs 1 else
  if c=2 then PackedUnitTruncation.MarkZero1601.hard.a else if c=3 then PackedUnitTruncation.MarkZero1601.hard.b else
  if c=20 then coords else seedWords ((c-4)/2) (c%2==0)

private theorem register_child (m : ℕ) (small : m < 8) (up : Bool) :
    registers (slot m up) = seedWords m up := by
  interval_cases m <;> cases up <;> rfl

private theorem firstHardChecked : Simd.stage HardReplay.ops terminalHigh (Rebate800Schedule.group 0)
    HardReplay.Through1600.output = some PackedUnitTruncation.MarkZero1601.hard :=
  checkRebate800Lower% "ordinary first hard" (some PackedUnitTruncation.MarkZero1601.hard)

private theorem firstHard : Rebate800Initial.HardAgrees 1 PackedUnitTruncation.MarkZero1601.hard :=
  @Rebate800Initial.ordinaryHard_step 0 _ _ (Or.inl rfl) Rebate800Initial.ordinaryHard_seed
    firstHardChecked

private def input : Inputs context count where
  regs := registers
  size := by decide
  coords_eq := rfl
  basePos s live := (seed_base live).1
  hardPos s live := by
    have agrees := (firstHard s live).1
    rw [reference] at agrees
    exact agrees.symm
  hardNeg s live := by
    have agrees := (firstHard s live).2
    rw [reference] at agrees
    exact agrees.symm
  child m small s live up := by
    rw [register_child m small up,seed_child live up]
    have fit : s < count := live.trans_lt (by decide)
    exact ((eval_view fit rfl (seed_evaluated small up)).trans
      (seedExpr_at (seed_base live).1 (seed_base live).2 up)).ge

private def columnInput (m : ℕ) (up : Bool) : Inputs context count :=
  input.withNeighbor (savedWords (m-1) up)

local macro "checkOrdinaryColumn " m:num up:term : tactic =>
  `(tactic| exact ⟨by decide +kernel,checkRebate800Lower% "ordinary first column" (some (savedWords $m $up))⟩)

private theorem columns_checked {m : ℕ} (small : m < 4) (up : Bool) :
    checkColumn (columnInput m up) m up (pieces m up) (savedWords m up) := by
  interval_cases m <;> cases up
  · checkOrdinaryColumn 0 false
  · checkOrdinaryColumn 0 true
  · checkOrdinaryColumn 1 false
  · checkOrdinaryColumn 1 true
  · checkOrdinaryColumn 2 false
  · checkOrdinaryColumn 2 true
  · checkOrdinaryColumn 3 false
  · checkOrdinaryColumn 3 true

theorem mark_bound {m s : ℕ} (small : m < 4) (live : s ≤ terminalHigh)
    (active : (m+1)*1601 ≤ s) (up : Bool) : (ordinaryReplay 1).marks m s up ≤ view (savedWords m up) s := by
  rw [reference]
  exact marks_of_columns input (fun _ fit => columns_checked fit) small (live.trans_lt (by decide)) live active up

def saved : TerminalWords := ⟨Simd.wordTable Simd.words PackedUnitTruncation.MarkZero1601.hard,
  fun m s up => view (savedWords m up) s⟩

theorem first_state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 1 saved := by
  have initialState := ordinaryReplay_sound large fits band scope side (j:=1) (by decide)
  unfold Rebate800Schedule.State at initialState ⊢
  rw [recorded_one,level_one] at initialState ⊢
  refine ⟨?_,?_⟩
  · intro d s cell
    have ⟨p,n⟩ := firstHard s cell.live
    simpa only [saved,p,n] using initialState.hard cell
  · intro d s m cell small active up
    have bounds := initialState.marked cell small active up
    have live := active.resolve_left (by decide : ¬ false=true)
    exact bounds.trans (by exact_mod_cast mark_bound small cell.live live up)

#print axioms mark_bound
#print axioms first_state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage1
