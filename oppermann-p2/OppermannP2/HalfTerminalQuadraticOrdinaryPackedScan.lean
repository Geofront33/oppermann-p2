import OppermannP2.HalfTerminalQuadraticOrdinaryPackedContinuation
import LegendreP2.JointTerminalCachedMasks

/-! Compute internal marked words while checking a block of consecutive physical stages. -/

namespace OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns

open LegendreP2 LegendreP2.FiniteSieve
open FiniteSieve.Packed (Pair)
open PackedUnitTruncation.Stage1601 (count)
open Rebate800Schedule (group active State)

set_option Elab.async false
set_option maxRecDepth 65000

noncomputable section

structure Plan where
  patches : ℕ → Bool → List (ℕ × ℤ)
  pieces : ℕ → Bool → List Piece

structure FourPairs where
  a : Pair
  b : Pair
  c : Pair
  d : Pair

def signedWord (pair : Pair) (up : Bool) : ℕ := if up then pair.a else pair.b

def FourPairs.word (p : FourPairs) : ℕ → Bool → ℕ
  | 0 => signedWord p.a
  | 1 => signedWord p.b
  | 2 => signedWord p.c
  | 3 => signedWord p.d
  | _ => fun _ => 0

private def evalPair (f : Bool → Option ℕ) : Option Pair := do
  return ⟨← f true, ← f false⟩

private theorem evalPair_read {f : Bool → Option ℕ} {pair : Pair} (accepted : evalPair f=some pair)
    (up : Bool) : f up=some (signedWord pair up) := by
  simp only [evalPair,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at accepted
  obtain ⟨upper,hu,lower,hl,rfl⟩ := accepted
  cases up <;> assumption

private def evaluateFull := PackedCache.evaluateShared count Simd.Cache.literal

private theorem evaluateFull_eq : evaluateFull=evaluate count := by
  unfold evaluateFull evaluate
  rw [Simd.Cache.literal_eq]

def evalChild (j : ℕ) (previous : PackedState) (plan : Plan) (m : ℕ) (up : Bool) : Option ℕ :=
  let ctx := stepContext j previous
  if checkPatches ctx m up (plan.patches m up) then
    evaluateFull (childRegisters previous) (patchExpr (translationExpr ctx m up) (plan.patches m up))
  else none

private theorem evalChild_checked {j : ℕ} {previous : PackedState} {plan : Plan} {m word : ℕ} {up : Bool}
    (accepted : evalChild j previous plan m up=some word) :
    checkPatches (stepContext j previous) m up (plan.patches m up)=true ∧
    evaluate count (childRegisters previous)
      (patchExpr (translationExpr (stepContext j previous) m up) (plan.patches m up))=some word := by
  dsimp only [evalChild] at accepted
  split at accepted
  · exact ⟨by assumption,by simpa only [evaluateFull_eq] using accepted⟩
  · contradiction

private def evalHigh (j : ℕ) (previous : PackedState) (plan : Plan) : Option FourPairs := do
  let build := evalChild j previous plan
  return ⟨←evalPair (build 4),←evalPair (build 5),←evalPair (build 6),←evalPair (build 7)⟩

private def FourPairs.highAt (p : FourPairs) (m : ℕ) (up : Bool) : ℕ := p.word (m-4) up

private theorem evalHigh_checked {j : ℕ} {previous : PackedState} {plan : Plan} {high : FourPairs}
    (accepted : evalHigh j previous plan=some high) : HighChecked j previous high.highAt plan.patches := by
  simp only [evalHigh,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at accepted
  obtain ⟨a,ha,b,hb,c,hc,d,hd,rfl⟩ := accepted
  intro m lo hi up
  interval_cases m
  · exact evalChild_checked (evalPair_read ha up)
  · exact evalChild_checked (evalPair_read hb up)
  · exact evalChild_checked (evalPair_read hc up)
  · exact evalChild_checked (evalPair_read hd up)

private def evalColumn (j : ℕ) (previous : PackedState) (nextHard : Pair) (high : FourPairs)
    (plan : Plan) (m : ℕ) (prior : Pair) (up : Bool) : Option ℕ :=
  let ctx := stepContext j previous
  let pieces := plan.pieces m up
  if checkRuns ctx count m up ((m+1)*ctx.group.score) pieces then
    let regs := stageRegisters previous ⟨nextHard,fun _ _ => 0⟩ high.highAt
    evaluateFull (fun c => if c=21 then signedWord prior up else regs c) (columnExpr ctx m up pieces)
  else none

private def zeroPair : Pair := ⟨0,0⟩

private def evalMarks (j : ℕ) (previous : PackedState) (nextHard : Pair) (high : FourPairs)
    (plan : Plan) : Option FourPairs := do
  let build := evalColumn j previous nextHard high plan
  let a ← evalPair (build 0 zeroPair)
  let b ← evalPair (build 1 a)
  let c ← evalPair (build 2 b)
  let d ← evalPair (build 3 c)
  return ⟨a,b,c,d⟩

private theorem evalColumn_checked {j m : ℕ} {previous : PackedState} {nextHard neighbor : Pair}
    {high : FourPairs} {plan : Plan} {up : Bool} {word : ℕ} {result : PackedState}
    (hardEq : result.hardWords=nextHard)
    (hardCheck : Simd.stage HardReplay.ops terminalHigh (group j) previous.hardWords=some result.hardWords)
    (highCheck : HighChecked j previous high.highAt plan.patches)
    (accepted : evalColumn j previous nextHard high plan m neighbor up=some word) :
    checkColumn ((prepare hardCheck highCheck).withNeighbor (signedWord neighbor up)) m up (plan.pieces m up) word := by
  dsimp only [evalColumn] at accepted
  split at accepted
  · refine ⟨by assumption,?_⟩
    simpa only [Inputs.withNeighbor,prepare,stageRegisters,hardEq,evaluateFull_eq] using accepted
  · contradiction

private def neighbors (marks : FourPairs) (m : ℕ) (up : Bool) : ℕ :=
  if m=0 then signedWord zeroPair up else marks.word (m-1) up

private theorem evalMarks_checked {j : ℕ} {previous : PackedState} {nextHard : Pair} {high : FourPairs}
    {plan : Plan} {marks : FourPairs}
    (hardCheck : Simd.stage HardReplay.ops terminalHigh (group j) previous.hardWords=some nextHard)
    (highCheck : HighChecked j previous high.highAt plan.patches)
    (accepted : evalMarks j previous nextHard high plan=some marks) :
    let result : PackedState := ⟨nextHard,marks.word⟩
    ∀ m < 4, ∀ up, checkColumn
      ((prepare (result:=result) hardCheck highCheck).withNeighbor (neighbors marks m up))
      m up (plan.pieces m up) (marks.word m up) := by
  simp only [evalMarks,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at accepted
  obtain ⟨a,ha,b,hb,c,hc,d,hd,rfl⟩ := accepted
  dsimp only
  intro m small up
  interval_cases m
  · exact evalColumn_checked rfl hardCheck highCheck (evalPair_read ha up)
  · exact evalColumn_checked rfl hardCheck highCheck (evalPair_read hb up)
  · exact evalColumn_checked rfl hardCheck highCheck (evalPair_read hc up)
  · exact evalColumn_checked rfl hardCheck highCheck (evalPair_read hd up)

def ready (j : ℕ) : Bool :=
  decide (0 < j ∧ j < Rebate800Schedule.count ∧ active j ∧ 0 < (group j).size)

def runStep (j : ℕ) (previous : PackedState) (plan : Plan) : Option PackedState := do
  if !ready j then none else
    let h ← Simd.stage HardReplay.ops terminalHigh (group j) previous.hardWords
    let high ← evalHigh j previous plan
    let marks ← evalMarks j previous h high plan
    return ⟨h,marks.word⟩

theorem runStep_sound {j n A lo hi : ℕ} {previous result : PackedState} {plan : Plan}
    (accepted : runStep j previous plan=some result)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n) (scope : hi ≤ 31296)
    (side : A=n^2 ∨ A=n*(n+1)) (prior : State n A lo j previous.read) : State n A lo (j+1) result.read := by
  unfold runStep at accepted
  split at accepted
  · contradiction
  next passed =>
    have conditions : ready j=true := by cases test : ready j <;> simp_all
    obtain ⟨positive,within,live,nonempty⟩ := of_decide_eq_true conditions
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at accepted
    obtain ⟨h,hardCheck,high,highEq,marks,markEq,rfl⟩ := accepted
    have highCheck := evalHigh_checked highEq
    have columns := evalMarks_checked hardCheck highCheck markEq
    have link (m : ℕ) (nonzero : 0 < m) (up : Bool) : neighbors marks m up=marks.word (m-1) up :=
      ite_eq_right (Nat.ne_of_gt nonzero)
    exact state_of_receipt_with hardCheck highCheck link columns positive within live nonempty
      large fits band scope side prior

def scan (j : ℕ) (previous : PackedState) : List Plan → Option PackedState
  | [] => some previous
  | plan::rest => do scan (j+1) (←runStep j previous plan) rest

theorem scan_sound {j n A lo hi : ℕ} {previous result : PackedState} {plans : List Plan}
    (accepted : scan j previous plans=some result)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n) (scope : hi ≤ 31296)
    (side : A=n^2 ∨ A=n*(n+1)) (prior : State n A lo j previous.read) :
    State n A lo (j+plans.length) result.read := by
  induction plans generalizing j previous with
  | nil =>
    obtain rfl : previous=result := Option.some.inj accepted
    simpa only [List.length_nil,Nat.add_zero] using prior
  | cons plan rest ih =>
    obtain ⟨next,step,continued⟩ := Option.bind_eq_some_iff.mp accepted
    have advanced := runStep_sound step large fits band scope side prior
    simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1 rest.length] using ih continued advanced

def scanReads (reads : ℕ → PackedState → Bool) (j : ℕ) (previous : PackedState) : List Plan → Option PackedState
  | [] => some previous
  | plan::rest => do
    let step ← runStep j previous plan
    if reads (j+1) step then scanReads reads (j+1) step rest else none

theorem scanReads_sound {j n A lo hi : ℕ} {previous result : PackedState} {plans : List Plan}
    {reads : ℕ → PackedState → Bool} (accepted : scanReads reads j previous plans=some result)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n) (scope : hi ≤ 31296)
    (side : A=n^2 ∨ A=n*(n+1)) (prior : State n A lo j previous.read) :
    State n A lo (j+plans.length) result.read ∧
      ∀ k, j<k → k≤j+plans.length → ∃ state : PackedState, State n A lo k state.read ∧ reads k state=true := by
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
      have advanced := runStep_sound transition large fits band scope side prior
      obtain ⟨finish,observed⟩ := ih continued advanced
      refine ⟨by simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1 rest.length] using finish,?_⟩
      intro k lower upper
      by_cases atFirst : k=j+1
      · subst k
        exact ⟨step,advanced,read⟩
      · simp only [List.length_cons] at upper
        exact observed k (by omega) (by omega)
    · contradiction

#print axioms runStep_sound
#print axioms scan_sound
#print axioms scanReads_sound

end
end OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns
