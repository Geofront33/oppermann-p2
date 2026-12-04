import OppermannP2.HalfTerminalQuadraticOrdinaryPlanPacked
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan

/-! Packed marked columns can certify a transition for any ordinary stage plan. -/

namespace OppermannP2.HalfTerminalQuadratic.OrdinaryPlan

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.Joint.Terminal.Machine (coords)
open PackedProgram (slot)
open RebatedPackedRuns (Context)
open OrdinaryPackedRuns
open private registers_slot child_slot from OppermannP2.HalfTerminalQuadraticOrdinaryPackedContinuation

set_option Elab.async false
set_option maxRecDepth 45000

noncomputable section

abbrev packedSize := PackedUnitTruncation.Stage1601.count

variable (plan : OrdinaryPlan)

def packedContext (j : ℕ) (previous : PackedState) : Context :=
  ⟨400,false,plan.level j,plan.level j-800,plan.hitCap j,plan.group j,previous.read,Rebate800Initial.hard⟩

theorem packedHard_at {j : ℕ} {previous result : PackedState}
    (accepted : Simd.stage HardReplay.ops terminalHigh (plan.group j) previous.hardWords = some result.hardWords) :
    Simd.Agrees Simd.words terminalHigh (hard (plan.packedContext j previous)) result.hardWords := by
  rw [HardReplay.ops_eq,Simd.leanWords_eq] at accepted
  have agrees : Simd.Agrees Simd.words terminalHigh previous.read.hard previous.hardWords :=
    fun _ _ => ⟨rfl,rfl⟩
  have comparison := Simd.stage_agrees Simd.words_correct (plan.certified j).score_pos agrees accepted
  intro s live
  obtain ⟨pos,neg⟩ := Rebate.ordinaryHard_at Grid.Q terminalHigh (plan.group j) previous.read.hard live
  exact ⟨pos.symm.trans (comparison s live).1,neg.symm.trans (comparison s live).2⟩

def ChildrenChecked (j : ℕ) (previous : PackedState) (high : ℕ → Bool → ℕ)
    (patches : ℕ → Bool → List (ℕ × ℤ)) : Prop :=
  ∀ m, 4 ≤ m → m < 8 → ∀ up,
    checkPatches (plan.packedContext j previous) m up (patches m up) = true ∧
    evaluate packedSize (childRegisters previous) (patchExpr (translationExpr (plan.packedContext j previous) m up) (patches m up))
      = some (high m up)

def packedInputs {j : ℕ} {previous result : PackedState} {high : ℕ → Bool → ℕ}
    {patches : ℕ → Bool → List (ℕ × ℤ)}
    (hardCheck : Simd.stage HardReplay.ops terminalHigh (plan.group j) previous.hardWords = some result.hardWords)
    (children : plan.ChildrenChecked j previous high patches) : Inputs (plan.packedContext j previous) packedSize where
  regs := stageRegisters previous result high
  size := by decide
  coords_eq := rfl
  basePos s live := (HardReplay.page_read HardReplay.pages_checked live).1.symm
  hardPos s live := (plan.packedHard_at (result:=result) hardCheck s live).1.symm
  hardNeg s live := (plan.packedHard_at (result:=result) hardCheck s live).2.symm
  child m small s live up := by
    rw [registers_slot m small up]
    by_cases low : m < 4
    · simp [Context.read,packedContext,Rebate.childAt,low,PackedState.read,saved]
    · rw [ite_eq_right low]
      have highM := Nat.le_of_not_gt low
      obtain ⟨valid,computed⟩ := children m highM small up
      exact packed_child_bound valid highM (live.trans_lt (by decide)) (by decide) rfl rfl rfl
        (by rw [child_slot]; rfl) computed

/-- The packed checks supply the usual physical invariant on every admissible scoring row. -/
theorem step_of_packed_columns {j n A lo hi : ℕ} {previous result : PackedState}
    {high : ℕ → Bool → ℕ} {patches : ℕ → Bool → List (ℕ × ℤ)} {runs : ℕ → Bool → List Piece}
    (hardCheck : Simd.stage HardReplay.ops terminalHigh (plan.group j) previous.hardWords = some result.hardWords)
    (children : plan.ChildrenChecked j previous high patches)
    (columns : ∀ m < 4, ∀ up, checkColumn ((plan.packedInputs hardCheck children).withNeighbor (result.marks (m-1) up))
      m up (runs m up) (result.marks m up))
    (positive : 0 < j) (within : j < plan.count)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n) (scope : hi ≤ 31296)
    (side : A=n^2 ∨ A=n*(n+1)) (prior : plan.State n A lo j previous.read) :
    plan.State n A lo (j+1) result.read := by
  have source := plan.step_sound within band scope side prior
    (base:=Rebate800Initial.hard) (fun cell => by
      rw [plan.prior_zero,←Rebate800Schedule.priorAt_zero] at cell ⊢
      exact (Rebate800Initial.base_bounds large fits band cell).1)
  unfold State at source ⊢
  rw [←plan.score_succ,show decide (j+1=0)=false by simp] at source ⊢
  have directed : Rebate.Sound 400 Grid.Q n A lo (plan.group j).score false (plan.priorAt 0)
      (plan.markedAt (j+1)) plan.weight (next (plan.packedContext j previous)) := by
    simpa only [next,packedContext,Nat.ne_of_gt positive,decide_false] using source
  exact sound_of_columns_with (plan.packedInputs hardCheck children) (by decide) directed
    (plan.packedHard_at hardCheck) (fun _ _ _ => rfl) columns

#print axioms step_of_packed_columns

end
end OppermannP2.HalfTerminalQuadratic.OrdinaryPlan
