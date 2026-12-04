import OppermannP2.HalfTerminalQuadraticOrdinaryPackedChildren
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryHard
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedData

/-! A single receipt advances every marked residual of a nonempty stage. -/

namespace OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns

open LegendreP2 LegendreP2.FiniteSieve
open FiniteSieve.Packed (Pair)
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.Joint.Packed (view)
open LegendreP2.Joint.Terminal.Machine (coords)
open PackedProgram (slot)
open PackedUnitTruncation.Stage1601 (count)
open Rebate800Schedule (group level hitCap certified active recordedStage State)
open RebatedPackedRuns (Context)
open private ordinary_advance from OppermannP2.HalfTerminalQuadraticRebate800OrdinaryReplay
open private baseRegs from OppermannP2.HalfTerminalQuadraticPackedUnitCandidate1601

set_option Elab.async false
set_option maxRecDepth 45000

noncomputable section

structure PackedState where
  hardWords : Pair
  marks : ℕ → Bool → ℕ

def PackedState.read (p : PackedState) : TerminalWords :=
  saved (Simd.wordTable Simd.words p.hardWords) p.marks

def stepContext (j : ℕ) (previous : PackedState) : Context :=
  ⟨400,false,level j,level j-800,hitCap j,group j,previous.read,Rebate800Initial.hard⟩

def childRegisters (previous : PackedState) (c : ℕ) : ℕ :=
  if c=0 then previous.hardWords.a else if c=1 then previous.hardWords.b else
  if c=20 then coords else previous.marks ((c-4)/2) (c%2==0)

def stageRegisters (previous result : PackedState) (high : ℕ → Bool → ℕ) (c : ℕ) : ℕ :=
  if c=0 then baseRegs 0 else if c=1 then baseRegs 1 else
  if c=2 then result.hardWords.a else if c=3 then result.hardWords.b else if c=20 then coords else
  let m := (c-4)/2
  (if m<4 then previous.marks else high) m (c%2==0)

private theorem registers_slot (m : ℕ) (small : m < 8) (up : Bool)
    (previous result : PackedState) (high : ℕ → Bool → ℕ) :
    stageRegisters previous result high (slot m up)=(if m<4 then previous.marks else high) m up := by
  interval_cases m <;> cases up <;> rfl

private theorem child_slot (previous : PackedState) (up : Bool) :
    childRegisters previous (slot 3 up)=previous.marks 3 up := by cases up <;> rfl

theorem hard_at {j : ℕ} {previous result : PackedState}
    (accepted : Simd.stage HardReplay.ops terminalHigh (group j) previous.hardWords=some result.hardWords) :
    Simd.Agrees Simd.words terminalHigh (hard (stepContext j previous)) result.hardWords := by
  rw [HardReplay.ops_eq,Simd.leanWords_eq] at accepted
  have agrees : Simd.Agrees Simd.words terminalHigh previous.read.hard previous.hardWords :=
    fun _ _ => ⟨rfl,rfl⟩
  have comparison := Simd.stage_agrees Simd.words_correct (certified j).score_pos agrees accepted
  intro s live
  obtain ⟨exactPos,exactNeg⟩ := Rebate.ordinaryHard_at Grid.Q terminalHigh (group j) previous.read.hard live
  exact ⟨exactPos.symm.trans (comparison s live).1,exactNeg.symm.trans (comparison s live).2⟩

def HighChecked (j : ℕ) (previous : PackedState) (high : ℕ → Bool → ℕ)
    (patches : ℕ → Bool → List (ℕ × ℤ)) : Prop :=
  ∀ m, 4 ≤ m → m < 8 → ∀ up,
    checkPatches (stepContext j previous) m up (patches m up)=true ∧
    evaluate count (childRegisters previous) (patchExpr (translationExpr (stepContext j previous) m up) (patches m up))=
      some (high m up)

def prepare {j : ℕ} {previous result : PackedState} {high : ℕ → Bool → ℕ} {patches : ℕ → Bool → List (ℕ × ℤ)}
    (hardCheck : Simd.stage HardReplay.ops terminalHigh (group j) previous.hardWords=some result.hardWords)
    (highCheck : HighChecked j previous high patches) : Inputs (stepContext j previous) count where
  regs := stageRegisters previous result high
  size := by decide
  coords_eq := rfl
  basePos s live := (HardReplay.page_read HardReplay.pages_checked live).1.symm
  hardPos s live := (hard_at hardCheck s live).1.symm
  hardNeg s live := (hard_at hardCheck s live).2.symm
  child m small s live up := by
    rw [registers_slot m small up]
    by_cases low : m<4
    · simp [Context.read,stepContext,Rebate.childAt,low,PackedState.read,saved]
    · rw [ite_eq_right low]
      have highM := Nat.le_of_not_gt low
      obtain ⟨valid,computed⟩ := highCheck m highM small up
      exact packed_child_bound valid highM (live.trans_lt (by decide)) (by decide) rfl rfl rfl
        (by rw [child_slot]; rfl) computed

theorem state_of_receipt_with {j n A lo hi : ℕ} {previous result : PackedState}
    {high neighbor : ℕ → Bool → ℕ} {patches : ℕ → Bool → List (ℕ × ℤ)} {runs : ℕ → Bool → List Piece}
    (hardCheck : Simd.stage HardReplay.ops terminalHigh (group j) previous.hardWords=some result.hardWords)
    (highCheck : HighChecked j previous high patches)
    (prior : ∀ m, 0 < m → ∀ up, neighbor m up=result.marks (m-1) up)
    (columns : ∀ m < 4, ∀ up, checkColumn ((prepare hardCheck highCheck).withNeighbor (neighbor m up))
      m up (runs m up) (result.marks m up))
    (positive : 0 < j) (within : j < Rebate800Schedule.count) (live : active j) (nonempty : 0 < (group j).size)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n) (scope : hi ≤ 31296)
    (side : A=n^2 ∨ A=n*(n+1)) (before : State n A lo j previous.read) : State n A lo (j+1) result.read := by
  have currentRecorded : recordedStage j = j := Nat.findGreatest_eq live
  have nextRecorded : recordedStage (j+1) = j+1 :=
    Nat.findGreatest_eq (Or.inr (by simpa using nonempty) : active (j+1))
  unfold State at before ⊢
  rw [currentRecorded] at before
  rw [nextRecorded,←Rebate800Schedule.group_score]
  have reference := ordinary_advance within nonempty le_rfl rfl band scope side before
    (fun cell => (Rebate800Initial.base_bounds large fits band cell).1)
  rw [←Rebate800Schedule.group_score] at reference
  have directed : Rebate.Sound 400 Grid.Q n A lo (group j).score false (Rebate800Schedule.priorAt 0)
      (Rebate800Schedule.markedAt (j+1)) Rebate800Schedule.weight (next (stepContext j previous)) := by
    simpa only [next,stepContext,Nat.ne_of_gt positive,decide_false] using reference
  have state := sound_of_columns_with (prepare hardCheck highCheck) (by decide) directed (hard_at hardCheck) prior columns
  simpa only [PackedState.read,stepContext,Nat.succ_ne_zero,decide_false] using state

theorem state_of_receipt {j n A lo hi : ℕ} {previous result : PackedState}
    {high : ℕ → Bool → ℕ} {patches : ℕ → Bool → List (ℕ × ℤ)} {runs : ℕ → Bool → List Piece}
    (hardCheck : Simd.stage HardReplay.ops terminalHigh (group j) previous.hardWords=some result.hardWords)
    (highCheck : HighChecked j previous high patches)
    (columns : ∀ m < 4, ∀ up, checkColumn ((prepare hardCheck highCheck).withNeighbor (result.marks (m-1) up))
      m up (runs m up) (result.marks m up))
    (positive : 0 < j) (within : j < Rebate800Schedule.count) (live : active j) (nonempty : 0 < (group j).size)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n) (scope : hi ≤ 31296)
    (side : A=n^2 ∨ A=n*(n+1)) (before : State n A lo j previous.read) : State n A lo (j+1) result.read :=
  state_of_receipt_with hardCheck highCheck (fun _ _ _ => rfl) columns positive within live nonempty
    large fits band scope side before

#print axioms state_of_receipt

end
end OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns
