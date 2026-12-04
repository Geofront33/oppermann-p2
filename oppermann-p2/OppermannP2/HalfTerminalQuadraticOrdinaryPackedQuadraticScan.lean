import OppermannP2.HalfTerminalQuadraticOrdinaryPackedQuadratic
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage

/-! Reuse the ordinary packed transition with an interval-selected quadratic word. -/

namespace OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns

open LegendreP2 LegendreP2.FiniteSieve
open FiniteSieve.Packed (Pair)
open LegendreP2.Joint.Packed (view)
open PackedUnitTruncation.Stage1601 (count)
open Rebate800Schedule (group active recordedStage State)
open PackedSpans (Inside Span select select_inside select_outside)
open private evalPair evalPair_read evalHigh evalHigh_checked evalColumn evalColumn_checked zeroPair
  from OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
open private ordinary_advance from OppermannP2.HalfTerminalQuadraticRebate800OrdinaryReplay

set_option Elab.async false
set_option maxRecDepth 65000

noncomputable section

structure QuadraticPlan where
  ordinary : Plan
  spans : ℕ → Bool → List Span

private def highWords (p : FourPairs) (m : ℕ) : Bool → ℕ := p.word (m-4)

private def evalColumnQ (j : ℕ) (previous : PackedState) (nextHard : Pair) (high : FourPairs)
    (plan : QuadraticPlan) (m : ℕ) (prior : Pair) (up : Bool) : Option ℕ := do
  let base ← evalColumn j previous nextHard high plan.ordinary m prior up
  if up then
    let ranges := plan.spans m true
    let quadratic ← evalQuadraticSpans j previous m ranges
    return select quadratic base ranges
  else return base

private theorem evalColumnQ_bound {j m s word : ℕ} {previous : PackedState} {nextHard prior : Pair}
    {high : FourPairs} {plan : QuadraticPlan} {up : Bool}
    (hardCheck : Simd.stage HardReplay.ops terminalHigh (group j) previous.hardWords=some nextHard)
    (highCheck : HighChecked j previous (highWords high) plan.ordinary.patches)
    (accepted : evalColumnQ j previous nextHard high plan m prior up=some word)
    (small : m < 4) (physical : s ≤ terminalHigh) (active : (m+1)*(group j).score ≤ s)
    (earlier : 0 < m → (next (stepContext j previous)).marks (m-1) s up ≤ view (signedWord prior up) s) :
    (next (stepContext j previous)).marks m s up ≤ view word s := by
  obtain ⟨base,readBase,remaining⟩ := Option.bind_eq_some_iff.mp accepted
  let target : PackedState := ⟨nextHard,fun _ _ => 0⟩
  have baseValid := evalColumn_checked (result:=target) rfl hardCheck highCheck readBase
  have contextActive : (m+1)*(stepContext j previous).group.score ≤ s := active
  have baseBound := column_bound baseValid (physical.trans_lt (by decide : terminalHigh<count))
    physical contextActive earlier
  cases up
  · change some base=some word at remaining
    obtain rfl := Option.some.inj remaining
    exact baseBound
  · obtain ⟨quad,quadChecked,join⟩ := Option.bind_eq_some_iff.mp remaining
    obtain rfl := Option.some.inj join
    by_cases inside : Inside s (plan.spans m true)
    · rw [select_inside inside]
      exact evalQuadraticSpans_bound quadChecked small inside
    · rw [select_outside inside]
      exact baseBound

private def evalMarksQ (j : ℕ) (previous : PackedState) (nextHard : Pair) (high : FourPairs)
    (plan : QuadraticPlan) : Option FourPairs := do
  let column := evalColumnQ j previous nextHard high plan
  let a ← evalPair (column 0 zeroPair)
  let b ← evalPair (column 1 a)
  let c ← evalPair (column 2 b)
  let d ← evalPair (column 3 c)
  return ⟨a,b,c,d⟩

private def priorPair (result : FourPairs) : ℕ → Pair
  | 1 => result.a
  | 2 => result.b
  | 3 => result.c
  | _ => zeroPair

private theorem previous_mark (result : FourPairs) {m : ℕ} (small : m<4) (positive : 0 < m) (up : Bool) :
    signedWord (priorPair result m) up = result.word (m-1) up := by
  interval_cases m <;> rfl

private theorem evalMarksQ_bound {j m s : ℕ} {previous : PackedState} {nextHard : Pair}
    {high : FourPairs} {plan : QuadraticPlan} {marks : FourPairs}
    (hardCheck : Simd.stage HardReplay.ops terminalHigh (group j) previous.hardWords=some nextHard)
    (highCheck : HighChecked j previous (highWords high) plan.ordinary.patches)
    (accepted : evalMarksQ j previous nextHard high plan=some marks)
    (small : m<4) (physical : s ≤ terminalHigh) (active : (m+1)*(group j).score ≤ s) (up : Bool) :
    (next (stepContext j previous)).marks m s up ≤ view (marks.word m up) s := by
  have actual (m : ℕ) (fit : m<4) :
      evalColumnQ j previous nextHard high plan m (priorPair marks m) up = some (marks.word m up) := by
    simp only [evalMarksQ,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at accepted
    obtain ⟨a,ha,b,hb,c,hc,d,hd,rfl⟩ := accepted
    interval_cases m
    · exact evalPair_read ha up
    · exact evalPair_read hb up
    · exact evalPair_read hc up
    · exact evalPair_read hd up
  induction m with
  | zero => exact evalColumnQ_bound hardCheck highCheck (actual 0 small) small physical active (by omega)
  | succ m ih =>
    apply evalColumnQ_bound hardCheck highCheck (actual (m+1) small) small physical active
    intro positive
    rw [previous_mark marks small positive]
    exact ih (by omega) ((Nat.mul_le_mul_right (group j).score (Nat.le_succ (m+1))).trans active)

private theorem pack_sound {j n A lo hi : ℕ} {previous result : PackedState}
    (hardCheck : Simd.stage HardReplay.ops terminalHigh (group j) previous.hardWords=some result.hardWords)
    (marked : ∀ m < 4, ∀ s ≤ terminalHigh, (m+1)*(group j).score ≤ s → ∀ up,
      (next (stepContext j previous)).marks m s up ≤ view (result.marks m up) s)
    (positive : 0 < j) (within : j < Rebate800Schedule.count) (live : active j) (nonempty : 0 < (group j).size)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n) (scope : hi ≤ 31296)
    (side : A=n^2 ∨ A=n*(n+1)) (before : State n A lo j previous.read) :
    State n A lo (j+1) result.read := by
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
  refine ⟨?_,?_⟩
  · intro d s cell
    obtain ⟨p,q⟩ := hard_at hardCheck s cell.live
    change (next (stepContext j previous)).hard.pos s = (Simd.wordTable Simd.words result.hardWords).pos s at p
    change (next (stepContext j previous)).hard.neg s = (Simd.wordTable Simd.words result.hardWords).neg s at q
    simpa only [PackedState.read,saved,p,q] using directed.hard cell
  · intro d s m cell small used up
    have atLevel : (m+1)*(group j).score ≤ s := used.resolve_left (by simp)
    exact (directed.marked cell small (Or.inr atLevel) up).trans
      (by exact_mod_cast marked m small s cell.live atLevel up)

def runStepQuadratic (j : ℕ) (previous : PackedState) (plan : QuadraticPlan) : Option PackedState := do
  if !ready j then none else
    let h ← Simd.stage HardReplay.ops terminalHigh (group j) previous.hardWords
    let high ← evalHigh j previous plan.ordinary
    let marks ← evalMarksQ j previous h high plan
    return ⟨h,marks.word⟩

theorem runStepQuadratic_sound {j n A lo hi : ℕ} {previous result : PackedState} {plan : QuadraticPlan}
    (accepted : runStepQuadratic j previous plan=some result)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n) (scope : hi ≤ 31296)
    (side : A=n^2 ∨ A=n*(n+1)) (prior : State n A lo j previous.read) :
    State n A lo (j+1) result.read := by
  unfold runStepQuadratic at accepted
  split at accepted
  · contradiction
  next passed =>
    have conditions : ready j=true := by cases test : ready j <;> simp_all
    obtain ⟨positive,within,live,nonempty⟩ := of_decide_eq_true conditions
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at accepted
    obtain ⟨h,hardCheck,high,highEq,marks,markEq,rfl⟩ := accepted
    refine pack_sound hardCheck (fun m small s physical atLevel up => ?_) positive within live nonempty
      large fits band scope side prior
    exact evalMarksQ_bound hardCheck (evalHigh_checked highEq) markEq small physical atLevel up

def scanReadsQuadratic (reads : ℕ → PackedState → Bool) (j : ℕ) (previous : PackedState) :
    List QuadraticPlan → Option PackedState
  | [] => some previous
  | plan::rest => do
    let step ← runStepQuadratic j previous plan
    if reads (j+1) step then scanReadsQuadratic reads (j+1) step rest else none

theorem scanReadsQuadratic_sound {j n A lo hi : ℕ} {previous result : PackedState} {plans : List QuadraticPlan}
    {reads : ℕ → PackedState → Bool} (accepted : scanReadsQuadratic reads j previous plans=some result)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n) (scope : hi ≤ 31296)
    (side : A=n^2 ∨ A=n*(n+1)) (prior : State n A lo j previous.read) :
    State n A lo (j+plans.length) result.read ∧
      ∀ k, j<k → k ≤ j+plans.length → ∃ state : PackedState, State n A lo k state.read ∧ reads k state=true := by
  induction plans generalizing j previous with
  | nil =>
    obtain rfl : previous=result := Option.some.inj accepted
    refine ⟨by simpa only [List.length_nil,Nat.add_zero] using prior,?_⟩
    intro k lower upper
    simp only [List.length_nil,Nat.add_zero] at upper
    omega
  | cons plan rest ih =>
    obtain ⟨step,transition,continued⟩ := Option.bind_eq_some_iff.mp accepted
    split at continued
    next read =>
      have advanced := runStepQuadratic_sound transition large fits band scope side prior
      obtain ⟨finish,observed⟩ := ih continued advanced
      refine ⟨by simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1 rest.length] using finish,?_⟩
      intro k lower upper
      by_cases atFirst : k=j+1
      · subst k
        exact ⟨step,advanced,read⟩
      · simp only [List.length_cons] at upper
        exact observed k (by omega) (by omega)
    · contradiction

open Rebate800StageReads (CertifiedBlock CoveredStages Evidence Range row_inputs check checkRouting)
open Rebate800RightEndpoints (BandColumn checkCoverAt)
open Rebate800Schedule (headSlot)

theorem certified_block_quadratic {guard start : ℕ} {plans : List QuadraticPlan}
    {input output : PackedState} {columns : ℕ → BandColumn} {ranges : ℕ → List Range}
    (checked :
      scanReadsQuadratic (fun slot p => check guard columns ranges slot p.read) start input plans=some output)
    (head : ∀ k, 1600≤k → k<8193 → start < headSlot k → headSlot k ≤ start+plans.length →
      checkCoverAt guard k 0 (columns k).bands = true)
    (tail : checkRouting ranges = true) :
    CertifiedBlock guard start (start+plans.length) input output := by
  intro known
  refine ⟨?_,?_⟩
  · intro n i band A side slot low high
    obtain ⟨large,fit,upper⟩ := row_inputs band
    have proof := scanReadsQuadratic_sound checked large fit band upper side (known large fit band upper side)
    obtain ⟨state,physical,read⟩ := proof.2 slot (by omega) (by omega)
    refine ⟨state.read,physical,Evidence.of_check ?_ tail read⟩
    intro k early late equal
    exact head k early late (by rw [equal]; omega) (by rw [equal]; omega)
  · intro n A lo hi large fit band upper side
    exact (scanReadsQuadratic_sound checked large fit band upper side (known large fit band upper side)).1

#print axioms runStepQuadratic_sound
#print axioms certified_block_quadratic

end
end OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns
