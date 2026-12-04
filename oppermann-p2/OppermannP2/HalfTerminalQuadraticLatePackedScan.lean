import OppermannP2.HalfTerminalQuadraticLatePackedStep

/-! Check consecutive late stages and record their selected physical observations. -/

namespace OppermannP2.HalfTerminalQuadratic.OrdinaryPlan

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.FiniteSieve.Packed (Pair)
open OrdinaryPackedRuns
open private evalPair evalPair_read evaluateFull evaluateFull_eq zeroPair neighbors from
  OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan

set_option Elab.async false
set_option maxRecDepth 65000

noncomputable section

variable (schedule : OrdinaryPlan)

private def evalLateColumn (j : ℕ) (prior : PackedState) (hardWords : Pair)
    (runs : ℕ → Bool → List Piece) (m : ℕ) (neighbor : Pair) (up : Bool) : Option ℕ :=
  let ctx := schedule.packedContext j prior
  let pieces := runs m up
  let regs := stageRegisters prior ⟨hardWords,fun _ _ => 0⟩ (fun _ _ => 0)
  if checkRuns ctx packedSize m up ((m+1)*ctx.group.score) pieces then
    evaluateFull (fun c => if c=21 then signedWord neighbor up else regs c) (columnExpr ctx m up pieces)
  else none

private def evalLateMarks (j : ℕ) (prior : PackedState) (hardWords : Pair)
    (runs : ℕ → Bool → List Piece) : Option FourPairs := do
  let build := schedule.evalLateColumn j prior hardWords runs
  let a ← evalPair (build 0 zeroPair)
  let b ← evalPair (build 1 a)
  let c ← evalPair (build 2 b)
  let d ← evalPair (build 3 c)
  return ⟨a,b,c,d⟩

private theorem late_column_checked {j m : ℕ} {prior result : PackedState} {hardWords near : Pair}
    {runs : ℕ → Bool → List Piece} {up : Bool} {word : ℕ}
    (hardEq : result.hardWords=hardWords)
    (hardCheck : Simd.stage HardReplay.ops terminalHigh (schedule.group j) prior.hardWords=some result.hardWords)
    (accepted : schedule.evalLateColumn j prior hardWords runs m near up=some word) :
    checkLateColumn ((schedule.packedLateInputs hardCheck).withNeighbor (signedWord near up)) m up (runs m up) word := by
  dsimp only [evalLateColumn] at accepted
  split at accepted
  · refine ⟨by assumption,?_⟩
    simpa only [LateInputs.withNeighbor,packedLateInputs,stageRegisters,hardEq,evaluateFull_eq] using accepted
  · contradiction

private theorem late_columns_checked {j : ℕ} {prior : PackedState} {hardWords : Pair}
    {runs : ℕ → Bool → List Piece} {marks : FourPairs}
    (hardCheck : Simd.stage HardReplay.ops terminalHigh (schedule.group j) prior.hardWords=some hardWords)
    (accepted : schedule.evalLateMarks j prior hardWords runs=some marks) :
    let result : PackedState := ⟨hardWords,marks.word⟩
    ∀ m < 4, ∀ up,
      checkLateColumn ((schedule.packedLateInputs (result:=result) hardCheck).withNeighbor (neighbors marks m up))
        m up (runs m up) (result.marks m up) := by
  simp only [evalLateMarks,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at accepted
  obtain ⟨a,ha,b,hb,c,hc,d,hd,rfl⟩ := accepted
  dsimp only
  intro m small up
  interval_cases m
  · exact schedule.late_column_checked rfl hardCheck (evalPair_read ha up)
  · exact schedule.late_column_checked rfl hardCheck (evalPair_read hb up)
  · exact schedule.late_column_checked rfl hardCheck (evalPair_read hc up)
  · exact schedule.late_column_checked rfl hardCheck (evalPair_read hd up)

def runLateStep (j : ℕ) (prior : PackedState) (runs : ℕ → Bool → List Piece) : Option PackedState := do
  let hardWords ← Simd.stage HardReplay.ops terminalHigh (schedule.group j) prior.hardWords
  let marks ← schedule.evalLateMarks j prior hardWords runs
  return ⟨hardWords,marks.word⟩

theorem runLateStep_sound {j n A lo hi : ℕ} {prior result : PackedState} {runs : ℕ → Bool → List Piece}
    (accepted : schedule.runLateStep j prior runs=some result)
    (late : terminalHigh < 5*(schedule.group j).score) (positive : 0 < j) (within : j < schedule.count)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n) (scope : hi ≤ 31296)
    (side : A=n^2 ∨ A=n*(n+1)) (before : schedule.State n A lo j prior.read) :
    schedule.State n A lo (j+1) result.read := by
  simp only [runLateStep,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at accepted
  obtain ⟨hardWords,hardCheck,marks,markCheck,rfl⟩ := accepted
  have columns := schedule.late_columns_checked hardCheck markCheck
  have agrees (m : ℕ) (nonzero : 0 < m) (up : Bool) : neighbors marks m up=marks.word (m-1) up :=
    ite_eq_right (Nat.ne_of_gt nonzero)
  exact schedule.step_of_late_columns_with late hardCheck agrees columns positive within large fits band scope side before

/-- Read all requested intermediate states while checking one consecutive block of physical stages. -/
def scanLateReads (observe : ℕ → PackedState → Bool) (j : ℕ) (prior : PackedState) :
    List (ℕ → Bool → List Piece) → Option PackedState
  | [] => some prior
  | runs::rest => do
    let result ← schedule.runLateStep j prior runs
    if observe (j+1) result then scanLateReads observe (j+1) result rest else none

theorem scanLateReads_sound {j n A lo hi : ℕ} {prior result : PackedState} {runs : List (ℕ → Bool → List Piece)}
    {observe : ℕ → PackedState → Bool} (accepted : schedule.scanLateReads observe j prior runs=some result)
    (late : ∀ k, j ≤ k → k < j+runs.length → terminalHigh < 5*(schedule.group k).score)
    (positive : 0 < j) (within : j+runs.length ≤ schedule.count)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n) (scope : hi ≤ 31296)
    (side : A=n^2 ∨ A=n*(n+1)) (before : schedule.State n A lo j prior.read) :
    schedule.State n A lo (j+runs.length) result.read ∧
      ∀ k, j < k → k ≤ j+runs.length → ∃ atStage : PackedState,
        schedule.State n A lo k atStage.read ∧ observe k atStage=true := by
  induction runs generalizing j prior with
  | nil =>
    obtain rfl : prior=result := Option.some.inj accepted
    exact ⟨by simpa using before,by intro k lo hi; simp only [List.length_nil,Nat.add_zero] at hi; omega⟩
  | cons first rest ih =>
    obtain ⟨step,transition,continued⟩ := Option.bind_eq_some_iff.mp accepted
    split at continued
    next read =>
      have later := schedule.runLateStep_sound transition (late j le_rfl (by simp)) positive
        (by simpa using lt_of_lt_of_le (show j < j+(first::rest).length by simp) within) large fits band scope side before
      have shifted : j+1+rest.length = j+(first::rest).length := by simp [Nat.add_assoc,Nat.add_comm]
      obtain ⟨finish,observed⟩ := ih continued
        (fun k lo hi => late k ((Nat.le_succ j).trans lo) (shifted ▸ hi))
        (Nat.succ_pos j) (shifted ▸ within) later
      refine ⟨shifted ▸ finish,?_⟩
      intro k lo hi
      by_cases atFirst : k=j+1
      · subst k
        exact ⟨step,later,read⟩
      · exact observed k (by omega) (shifted ▸ hi)
    · contradiction

#print axioms runLateStep_sound
#print axioms scanLateReads_sound

end
end OppermannP2.HalfTerminalQuadratic.OrdinaryPlan
