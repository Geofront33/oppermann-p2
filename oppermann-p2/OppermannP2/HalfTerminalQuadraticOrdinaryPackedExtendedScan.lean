import OppermannP2.HalfTerminalQuadraticOrdinaryPackedExtendedColumns
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage

namespace OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns

open LegendreP2 LegendreP2.FiniteSieve
open FiniteSieve.Packed (Pair)
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.Joint.Packed (view)
open PackedProgram (slot)
open PackedUnitTruncation.Stage1601 (count)
open Rebate800Schedule (group level active recordedStage State)
open Rebate800StageReads (AnchorSound CertifiedBlock CoveredStages Evidence check checkRouting)
open private evalHigh evalPair evalPair_read evalHigh_checked evalChild_checked
  evaluateFull evaluateFull_eq neighbors zeroPair from OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
open private ordinary_advance from OppermannP2.HalfTerminalQuadraticRebate800OrdinaryReplay
open private child_slot from OppermannP2.HalfTerminalQuadraticOrdinaryPackedContinuation

set_option Elab.async false
set_option maxRecDepth 65000

noncomputable section

private def withExtraRegisters (base : ℕ → ℕ) (extra : Pair) (register : ℕ) : ℕ :=
  if register = 22 then extra.a else if register = 23 then extra.b else base register

private def highWords (p : FourPairs) (m : ℕ) : Bool → ℕ := p.word (m-4)

private def ExtraChecked (j : ℕ) (previous : PackedState) (plan : Plan) (extra : Pair) : Prop :=
  ∀ up, evalChild j previous plan 8 up = some (signedWord extra up)

private def prepareExtended {j : ℕ} {previous result : PackedState} {plan : Plan} {high : FourPairs} {extra : Pair}
    (hardCheck : Simd.stage HardReplay.ops terminalHigh (group j) previous.hardWords = some result.hardWords)
    (highCheck : HighChecked j previous (highWords high) plan.patches)
    (extraCheck : ExtraChecked j previous plan extra) : ExtendedInputs (stepContext j previous) count := by
  let base := prepare hardCheck highCheck
  refine {
    regs := withExtraRegisters base.regs extra
    size := base.size
    coords_eq := base.coords_eq
    basePos := base.basePos
    hardPos := base.hardPos
    hardNeg := base.hardNeg
    child := ?_
    extraChild := ?_ }
  · intro m small s live up
    have first : slot m up≠22 := by cases up <;> simp [slot] <;> omega
    have second : slot m up≠23 := by cases up <;> simp [slot] <;> omega
    simpa only [withExtraRegisters,ite_eq_right first,ite_eq_right second] using base.child m small s live up
  · intro s live up
    obtain ⟨valid,computed⟩ := evalChild_checked (extraCheck up)
    have bound := packed_child_bound valid (by decide) (live.trans_lt (by decide)) (by decide) rfl rfl rfl
      (by rw [child_slot]; rfl) computed
    cases up <;> exact bound

private def evalExtendedColumn (j : ℕ) (previous : PackedState) (nextHard : Pair) (high : FourPairs)
    (extra : Pair) (plan : Plan) (m : ℕ) (prior : Pair) (up : Bool) : Option ℕ :=
  let ctx := stepContext j previous
  let pieces := plan.pieces m up
  if checkExtendedRuns ctx count m up ((m+1)*ctx.group.score) pieces then
    let regs := withExtraRegisters (stageRegisters previous ⟨nextHard,fun _ _ => 0⟩ (highWords high)) extra
    evaluateFull (fun c => if c = 21 then signedWord prior up else regs c) (extendedColumnExpr ctx m up pieces)
  else none

private def evalExtendedMarks (j : ℕ) (previous : PackedState) (nextHard : Pair) (high : FourPairs)
    (extra : Pair) (plan : Plan) : Option FourPairs := do
  let build := evalExtendedColumn j previous nextHard high extra plan
  let a ← evalPair (build 0 zeroPair)
  let b ← evalPair (build 1 a)
  let c ← evalPair (build 2 b)
  let d ← evalPair (build 3 c)
  return ⟨a,b,c,d⟩

private theorem evalExtendedColumn_checked {j m : ℕ} {previous : PackedState} {nextHard neighbor extra : Pair}
    {high : FourPairs} {plan : Plan} {up : Bool} {word : ℕ} {result : PackedState}
    (hardEq : result.hardWords = nextHard)
    (hardCheck : Simd.stage HardReplay.ops terminalHigh (group j) previous.hardWords = some result.hardWords)
    (highCheck : HighChecked j previous (highWords high) plan.patches) (extraCheck : ExtraChecked j previous plan extra)
    (accepted : evalExtendedColumn j previous nextHard high extra plan m neighbor up = some word) :
    checkExtendedColumn ((prepareExtended hardCheck highCheck extraCheck).withNeighbor (signedWord neighbor up))
      m up (plan.pieces m up) word := by
  dsimp only [evalExtendedColumn] at accepted
  split at accepted
  · refine ⟨by assumption,?_⟩
    have sameRegs : stageRegisters previous result (highWords high) =
        stageRegisters previous ⟨nextHard,fun _ _ => 0⟩ (highWords high) := by
      funext c
      simp only [stageRegisters,hardEq]
    simpa only [ExtendedInputs.withNeighbor,Inputs.withNeighbor,prepareExtended,prepare,
      sameRegs,evaluateFull_eq] using accepted
  · contradiction

private theorem evalExtendedMarks_checked {j : ℕ} {previous : PackedState} {nextHard extra : Pair} {high : FourPairs}
    {plan : Plan} {marks : FourPairs}
    (hardCheck : Simd.stage HardReplay.ops terminalHigh (group j) previous.hardWords = some nextHard)
    (highCheck : HighChecked j previous (highWords high) plan.patches) (extraCheck : ExtraChecked j previous plan extra)
    (accepted : evalExtendedMarks j previous nextHard high extra plan = some marks) :
    let result : PackedState := ⟨nextHard,marks.word⟩
    ∀ m < 4, ∀ up, checkExtendedColumn
      ((prepareExtended (result:=result) hardCheck highCheck extraCheck).withNeighbor (neighbors marks m up))
      m up (plan.pieces m up) (marks.word m up) := by
  simp only [evalExtendedMarks,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at accepted
  obtain ⟨a,ha,b,hb,c,hc,d,hd,rfl⟩ := accepted
  dsimp only
  intro m small up
  interval_cases m
  · exact evalExtendedColumn_checked rfl hardCheck highCheck extraCheck (evalPair_read ha up)
  · exact evalExtendedColumn_checked rfl hardCheck highCheck extraCheck (evalPair_read hb up)
  · exact evalExtendedColumn_checked rfl hardCheck highCheck extraCheck (evalPair_read hc up)
  · exact evalExtendedColumn_checked rfl hardCheck highCheck extraCheck (evalPair_read hd up)

def runStepExtended (j : ℕ) (previous : PackedState) (plan : Plan) : Option PackedState := do
  if !ready j then none else
    let hard ← Simd.stage HardReplay.ops terminalHigh (group j) previous.hardWords
    let high ← evalHigh j previous plan
    let extra ← evalPair (evalChild j previous plan 8)
    let marks ← evalExtendedMarks j previous hard high extra plan
    return ⟨hard,marks.word⟩

theorem runStepExtended_sound {j n A lo hi : ℕ} {previous result : PackedState} {plan : Plan}
    (accepted : runStepExtended j previous plan = some result)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n) (scope : hi ≤ 31296)
    (side : A = n^2 ∨ A = n*(n+1)) (prior : State n A lo j previous.read) : State n A lo (j+1) result.read := by
  unfold runStepExtended at accepted
  split at accepted
  · contradiction
  next passed =>
    have conditions : ready j = true := by cases test : ready j <;> simp_all
    obtain ⟨positive,within,live,nonempty⟩ := of_decide_eq_true conditions
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at accepted
    obtain ⟨h,hardCheck,high,highEq,extra,extraEq,marks,markEq,rfl⟩ := accepted
    have highCheck := evalHigh_checked highEq
    have extraCheck : ExtraChecked j previous plan extra := evalPair_read extraEq
    have columns := evalExtendedMarks_checked hardCheck highCheck extraCheck markEq
    have currentRecorded : recordedStage j = j := Nat.findGreatest_eq live
    have nextRecorded : recordedStage (j+1)=j+1 :=
      Nat.findGreatest_eq (Or.inr (by simpa using nonempty) : active (j+1))
    unfold State at prior ⊢
    rw [currentRecorded] at prior
    rw [nextRecorded,←Rebate800Schedule.group_score,show decide (j+1 = 0)=false by simp]
    have source := ordinary_advance within nonempty le_rfl rfl band scope side prior
      (fun cell => (Rebate800Initial.base_bounds large fits band cell).1)
    rw [←Rebate800Schedule.group_score] at source
    have directed : Rebate.Sound 400 Grid.Q n A lo (group j).score false (Rebate800Schedule.priorAt 0)
        (Rebate800Schedule.markedAt (j+1)) Rebate800Schedule.weight (next (stepContext j previous)) := by
      simpa only [next,stepContext,Nat.ne_of_gt positive,decide_false] using source
    refine ⟨?_,?_⟩
    · intro d s cell
      obtain ⟨pos,neg⟩ := hard_at (result:=⟨h,marks.word⟩) hardCheck s cell.live
      change (next (stepContext j previous)).hard.pos s = (Simd.wordTable Simd.words h).pos s at pos
      change (next (stepContext j previous)).hard.neg s = (Simd.wordTable Simd.words h).neg s at neg
      simpa only [PackedState.read,saved,pos,neg] using directed.hard cell
    · intro d s m cell small allowed up
      have earlier (j : ℕ) (positive : 0 < j) (up : Bool) : neighbors marks j up = marks.word (j-1) up :=
        ite_eq_right (Nat.ne_of_gt positive)
      have act := allowed.resolve_left (by decide : ¬false = true)
      have bound := extended_marks_of_columns (prepareExtended hardCheck highCheck extraCheck)
        earlier columns small (cell.live.trans_lt (by decide)) cell.live act up
      exact (directed.marked cell small allowed up).trans (by exact_mod_cast bound)

def runStepMixed (j : ℕ) (previous : PackedState) (plan : Plan) : Option PackedState :=
  if 1216 ≤ j ∧ j < 1224 then runStepExtended j previous plan else runStep j previous plan

private theorem runStepMixed_sound {j n A lo hi : ℕ} {previous result : PackedState} {plan : Plan}
    (accepted : runStepMixed j previous plan = some result)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n) (scope : hi ≤ 31296)
    (side : A = n^2 ∨ A = n*(n+1)) (prior : State n A lo j previous.read) : State n A lo (j+1) result.read := by
  unfold runStepMixed at accepted
  split at accepted
  · exact runStepExtended_sound accepted large fits band scope side prior
  · exact runStep_sound accepted large fits band scope side prior

def scanReadsMixed (reads : ℕ → PackedState → Bool) (j : ℕ) (previous : PackedState) : List Plan → Option PackedState
  | [] => some previous
  | plan::rest => do
    let step ← runStepMixed j previous plan
    if reads (j+1) step then scanReadsMixed reads (j+1) step rest else none

theorem scanReadsMixed_sound {j n A lo hi : ℕ} {previous result : PackedState} {plans : List Plan}
    {reads : ℕ → PackedState → Bool} (accepted : scanReadsMixed reads j previous plans = some result)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n) (scope : hi ≤ 31296)
    (side : A = n^2 ∨ A = n*(n+1)) (prior : State n A lo j previous.read) :
    State n A lo (j+plans.length) result.read ∧
      ∀ k, j < k → k ≤ j+plans.length → ∃ state : PackedState, State n A lo k state.read ∧ reads k state = true := by
  induction plans generalizing j previous with
  | nil =>
    obtain rfl : previous = result := Option.some.inj accepted
    refine ⟨by simpa only [List.length_nil,Nat.add_zero] using prior,?_⟩
    intro k lower upper
    simp only [List.length_nil,Nat.add_zero] at upper
    omega
  | cons plan rest ih =>
    obtain ⟨step,transition,continued⟩ := Option.bind_eq_some_iff.mp accepted
    split at continued
    next read =>
      have advanced := runStepMixed_sound transition large fits band scope side prior
      obtain ⟨finish,observed⟩ := ih continued advanced
      refine ⟨by simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1 rest.length] using finish,?_⟩
      intro k lower upper
      by_cases atFirst : k = j+1
      · subst k
        exact ⟨step,advanced,read⟩
      · simp only [List.length_cons] at upper
        exact observed k (by omega) (by omega)
    · contradiction

theorem certified_block_mixed {guard start : ℕ} {plans : List Plan} {input output : PackedState}
    {columns : ℕ → Rebate800RightEndpoints.BandColumn} {ranges : ℕ → List Rebate800StageReads.Range}
    (checked : scanReadsMixed (fun slot p => check guard columns ranges slot p.read) start input plans = some output)
    (head : ∀ k, 1600 ≤ k → k < 8193 → start < Rebate800Schedule.headSlot k →
      Rebate800Schedule.headSlot k ≤ start+plans.length →
      Rebate800RightEndpoints.checkCoverAt guard k 0 (columns k).bands = true)
    (tail : checkRouting ranges = true) : CertifiedBlock guard start (start+plans.length) input output := by
  intro known
  constructor
  · intro n i band A side slot low high
    obtain ⟨large,fit,scope⟩ := Rebate800StageReads.row_inputs band
    obtain ⟨packed,physical,read⟩ :=
      (scanReadsMixed_sound checked large fit band scope side (known large fit band scope side)).2
        slot (by omega) (by omega)
    exact ⟨packed.read,physical,Rebate800StageReads.Evidence.of_check
      (fun k a b atSlot => head k a b (by omega) (by omega)) tail read⟩
  · intro n A lo hi large fit band scope side
    exact (scanReadsMixed_sound checked large fit band scope side (known large fit band scope side)).1

#print axioms scanReadsMixed_sound
#print axioms certified_block_mixed

end
end OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns
