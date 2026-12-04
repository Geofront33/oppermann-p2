import OppermannP2.HalfTerminalQuadraticOrdinaryPackedQuadraticScan
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedFullChild

/-! Numeric blocks can reuse affine full-weight high children and quadratic marked runs. -/

namespace OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns

open LegendreP2 LegendreP2.FiniteSieve
open FiniteSieve.Packed (Pair)
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.Joint.Packed (view)
open PackedUnitTruncation.Stage1601 (count)
open Rebate800Schedule (group active State)
open Rebate800StageReads (CertifiedBlock Evidence Range row_inputs check checkRouting)
open Rebate800RightEndpoints (BandColumn checkCoverAt)
open RebatedPackedRuns (Context)
open PackedSpans (Inside Span select_inside select_outside)
open private baseRegs from OppermannP2.HalfTerminalQuadraticPackedUnitCandidate1601
open private registers_slot child_slot from OppermannP2.HalfTerminalQuadraticOrdinaryPackedContinuation
open private evalPair evalPair_read evalChild_checked evalColumn evaluateFull evaluateFull_eq
  from OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
open private evalColumnQ evalMarksQ priorPair previous_mark pack_sound
  from OppermannP2.HalfTerminalQuadraticOrdinaryPackedQuadraticScan

set_option Elab.async false
set_option maxRecDepth 65000

noncomputable section

structure FullQuadraticPlan where
  quadratic : QuadraticPlan
  fullRuns : ℕ → List Span

private def highWordsFull (p : FourPairs) (m : ℕ) : Bool → ℕ := p.word (m-4)

private def highRegisters (previous : PackedState) (register : ℕ) : ℕ :=
  if register = 24 then baseRegs 0 else childRegisters previous register

private def HighBounds (j : ℕ) (previous : PackedState) (high : FourPairs) : Prop :=
  ∀ m, 4 ≤ m → m < 8 → ∀ s ≤ terminalHigh, ∀ up,
    (stepContext j previous).read m s up ≤ view (highWordsFull high m up) s

private def evalHighChildFull (j : ℕ) (previous : PackedState) (plan : FullQuadraticPlan) (m : ℕ) (up : Bool) : Option ℕ :=
  if up then
    let ctx := stepContext j previous
    let patches := plan.quadratic.ordinary.patches m true
    if checkPatches ctx m true patches then
      evaluateFull (highRegisters previous)
        (patchExpr (fullRunsExpr (translationExpr ctx m true) (fullChildExpr ctx m 24) (plan.fullRuns m)) patches)
    else none
  else evalChild j previous plan.quadratic.ordinary m false

private theorem evalHighChildFull_bound {j m s word : ℕ} {previous : PackedState} {plan : FullQuadraticPlan} {up : Bool}
    (accepted : evalHighChildFull j previous plan m up = some word) (high : 4 ≤ m) (live : s ≤ terminalHigh) :
    (stepContext j previous).read m s up ≤ view word s := by
  have fits : s < count := live.trans_lt (by decide)
  cases up
  · have acceptedLower : evalChild j previous plan.quadratic.ordinary m false = some word := accepted
    obtain ⟨valid,checked⟩ := evalChild_checked acceptedLower
    exact packed_child_bound valid high fits (by decide) rfl rfl rfl (by rw [child_slot]; rfl) checked
  · by_cases valid : checkPatches (stepContext j previous) m true (plan.quadratic.ordinary.patches m true)=true
    · have checked : evaluateFull (highRegisters previous)
          (patchExpr (fullRunsExpr (translationExpr (stepContext j previous) m true)
            (fullChildExpr (stepContext j previous) m 24) (plan.fullRuns m))
            (plan.quadratic.ordinary.patches m true))=some word := by
        simpa only [evalHighChildFull,ite_eq_left (show true=true from rfl),ite_eq_left valid,ite_eq_left True.intro]
          using accepted
      have base : (digit (highRegisters previous 24) s:ℤ)=(stepContext j previous).base.pos s :=
        (HardReplay.page_read HardReplay.pages_checked live).1.symm
      exact packed_full_child_bound valid high rfl fits (by decide) rfl base rfl rfl rfl
        (by simpa only [evaluateFull_eq] using checked)
    · simp [evalHighChildFull,valid] at accepted

private def evalHighFull (j : ℕ) (previous : PackedState) (plan : FullQuadraticPlan) : Option FourPairs := do
  let child := evalHighChildFull j previous plan
  return ⟨←evalPair (child 4),←evalPair (child 5),←evalPair (child 6),←evalPair (child 7)⟩

private theorem evalHighFull_bounds {j : ℕ} {previous : PackedState} {plan : FullQuadraticPlan} {high : FourPairs}
    (accepted : evalHighFull j previous plan = some high) : HighBounds j previous high := by
  simp only [evalHighFull,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at accepted
  obtain ⟨a,ha,b,hb,c,hc,d,hd,rfl⟩ := accepted
  intro m lower upper s live up
  interval_cases m
  · exact evalHighChildFull_bound (evalPair_read ha up) lower live
  · exact evalHighChildFull_bound (evalPair_read hb up) lower live
  · exact evalHighChildFull_bound (evalPair_read hc up) lower live
  · exact evalHighChildFull_bound (evalPair_read hd up) lower live

private def prepareFull {j : ℕ} {previous result : PackedState} {high : FourPairs}
    (hardCheck : Simd.stage HardReplay.ops terminalHigh (group j) previous.hardWords = some result.hardWords)
    (children : HighBounds j previous high) : Inputs (stepContext j previous) count where
  regs := stageRegisters previous result (highWordsFull high)
  size := by decide
  coords_eq := rfl
  basePos s live := (HardReplay.page_read HardReplay.pages_checked live).1.symm
  hardPos s live := (hard_at hardCheck s live).1.symm
  hardNeg s live := (hard_at hardCheck s live).2.symm
  child m small s live up := by
    rw [registers_slot m small up]
    by_cases lower : m < 4
    · simp [Context.read,stepContext,Rebate.childAt,lower,PackedState.read,saved]
    · rw [ite_eq_right lower]
      exact children m (Nat.le_of_not_gt lower) small s live up

private theorem evalColumn_full_bound {j m s word : ℕ} {previous : PackedState} {nextHard prior : Pair}
    {high : FourPairs} {plan : QuadraticPlan} {up : Bool}
    (hardCheck : Simd.stage HardReplay.ops terminalHigh (group j) previous.hardWords = some nextHard)
    (children : HighBounds j previous high)
    (accepted : evalColumnQ j previous nextHard high plan m prior up = some word)
    (small : m < 4) (physical : s ≤ terminalHigh) (active : (m+1)*(group j).score ≤ s)
    (earlier : 0 < m → (next (stepContext j previous)).marks (m-1) s up ≤ view (signedWord prior up) s) :
    (next (stepContext j previous)).marks m s up ≤ view word s := by
  obtain ⟨base,readBase,remaining⟩ := Option.bind_eq_some_iff.mp accepted
  let target : PackedState := ⟨nextHard,fun _ _ => 0⟩
  have baseValid : checkColumn ((prepareFull (result:=target) hardCheck children).withNeighbor (signedWord prior up))
      m up (plan.ordinary.pieces m up) base := by
    dsimp only [evalColumn] at readBase
    split at readBase
    · refine ⟨by assumption,?_⟩
      change evaluateFull (fun c => if c=21 then signedWord prior up else stageRegisters previous target (highWordsFull high) c)
        (columnExpr (stepContext j previous) m up (plan.ordinary.pieces m up))=some base at readBase
      simpa only [Inputs.withNeighbor,prepareFull,evaluateFull_eq] using readBase
    · contradiction
  have contextActive : (m+1)*(stepContext j previous).group.score ≤ s := active
  have baseBound := column_bound baseValid (physical.trans_lt (by decide : terminalHigh < count))
    physical contextActive earlier
  cases up
  · change some base = some word at remaining
    obtain rfl := Option.some.inj remaining
    exact baseBound
  · obtain ⟨quad,quadChecked,join⟩ := Option.bind_eq_some_iff.mp remaining
    obtain rfl := Option.some.inj join
    by_cases inside : Inside s (plan.spans m true)
    · rw [select_inside inside]
      exact evalQuadraticSpans_bound quadChecked small inside
    · rw [select_outside inside]
      exact baseBound

private theorem evalMarksFull_bound {j m s : ℕ} {previous : PackedState} {nextHard : Pair}
    {high : FourPairs} {plan : QuadraticPlan} {marks : FourPairs}
    (hardCheck : Simd.stage HardReplay.ops terminalHigh (group j) previous.hardWords = some nextHard)
    (children : HighBounds j previous high) (accepted : evalMarksQ j previous nextHard high plan = some marks)
    (small : m < 4) (physical : s ≤ terminalHigh) (active : (m+1)*(group j).score ≤ s) (up : Bool) :
    (next (stepContext j previous)).marks m s up ≤ view (marks.word m up) s := by
  have actual (m : ℕ) (fit : m < 4) :
      evalColumnQ j previous nextHard high plan m (priorPair marks m) up = some (marks.word m up) := by
    simp only [evalMarksQ,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at accepted
    obtain ⟨a,ha,b,hb,c,hc,d,hd,rfl⟩ := accepted
    interval_cases m
    · exact evalPair_read ha up
    · exact evalPair_read hb up
    · exact evalPair_read hc up
    · exact evalPair_read hd up
  induction m with
  | zero => exact evalColumn_full_bound hardCheck children (actual 0 small) small physical active (by omega)
  | succ m ih =>
    apply evalColumn_full_bound hardCheck children (actual (m+1) small) small physical active
    intro positive
    rw [previous_mark marks small positive]
    exact ih (by omega) ((Nat.mul_le_mul_right (group j).score (Nat.le_succ (m+1))).trans active)

def runStepFullQuadratic (j : ℕ) (previous : PackedState) (plan : FullQuadraticPlan) : Option PackedState := do
  if !ready j then none else
    let hard ← Simd.stage HardReplay.ops terminalHigh (group j) previous.hardWords
    let high ← evalHighFull j previous plan
    let marks ← evalMarksQ j previous hard high plan.quadratic
    return ⟨hard,marks.word⟩

theorem runStepFullQuadratic_sound {j n A lo hi : ℕ} {previous result : PackedState} {plan : FullQuadraticPlan}
    (accepted : runStepFullQuadratic j previous plan = some result)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n) (scope : hi ≤ 31296)
    (side : A = n^2 ∨ A = n*(n+1)) (prior : State n A lo j previous.read) : State n A lo (j+1) result.read := by
  unfold runStepFullQuadratic at accepted
  split at accepted
  · contradiction
  next passed =>
    have conditions : ready j = true := by cases test : ready j <;> simp_all
    obtain ⟨positive,within,live,nonempty⟩ := of_decide_eq_true conditions
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at accepted
    obtain ⟨h,hardCheck,high,highEq,marks,markEq,rfl⟩ := accepted
    refine pack_sound hardCheck (fun m small s physical atLevel up => ?_) positive within live nonempty
      large fits band scope side prior
    exact evalMarksFull_bound hardCheck (evalHighFull_bounds highEq) markEq small physical atLevel up

def scanReadsFullQuadratic (reads : ℕ → PackedState → Bool) (j : ℕ) (previous : PackedState) :
    List FullQuadraticPlan → Option PackedState
  | [] => some previous
  | plan::rest => do
    let step ← runStepFullQuadratic j previous plan
    if reads (j+1) step then scanReadsFullQuadratic reads (j+1) step rest else none

theorem scanReadsFullQuadratic_sound {j n A lo hi : ℕ} {previous result : PackedState} {plans : List FullQuadraticPlan}
    {reads : ℕ → PackedState → Bool} (accepted : scanReadsFullQuadratic reads j previous plans = some result)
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
      have advanced := runStepFullQuadratic_sound transition large fits band scope side prior
      obtain ⟨finish,observed⟩ := ih continued advanced
      refine ⟨by simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1 rest.length] using finish,?_⟩
      intro k lower upper
      by_cases atFirst : k = j+1
      · subst k
        exact ⟨step,advanced,read⟩
      · simp only [List.length_cons] at upper
        exact observed k (by omega) (by omega)
    · contradiction

theorem certified_block_full_quadratic {guard start : ℕ} {plans : List FullQuadraticPlan}
    {input output : PackedState} {columns : ℕ → BandColumn} {ranges : ℕ → List Range}
    (checked : scanReadsFullQuadratic (fun slot p => check guard columns ranges slot p.read) start input plans = some output)
    (head : ∀ k, 1600 ≤ k → k < 8193 → start < Rebate800Schedule.headSlot k →
      Rebate800Schedule.headSlot k ≤ start+plans.length → checkCoverAt guard k 0 (columns k).bands = true)
    (tail : checkRouting ranges = true) : CertifiedBlock guard start (start+plans.length) input output := by
  intro known
  constructor
  · intro n i band A side slot low high
    obtain ⟨large,fit,scope⟩ := row_inputs band
    obtain ⟨packed,physical,read⟩ :=
      (scanReadsFullQuadratic_sound checked large fit band scope side (known large fit band scope side)).2
        slot (by omega) (by omega)
    exact ⟨packed.read,physical,Evidence.of_check
      (fun k a b atSlot => head k a b (by omega) (by omega)) tail read⟩
  · intro n A lo hi large fit band upper side
    exact (scanReadsFullQuadratic_sound checked large fit band upper side (known large fit band upper side)).1

#print axioms runStepFullQuadratic_sound
#print axioms certified_block_full_quadratic

end
end OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns
