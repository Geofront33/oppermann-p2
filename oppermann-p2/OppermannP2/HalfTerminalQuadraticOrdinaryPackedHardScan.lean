import OppermannP2.HalfTerminalQuadraticOrdinaryPackedExtendedScan
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedFullScan
import OppermannP2.HalfTerminalQuadraticRebate800HardScan

/-! The marked scan uses the same ordinary hard transition in every recipe.
The common scan induction exports this invariant on the very witnesses whose
mark and fee readouts were checked. -/

namespace OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns

open LegendreP2.FiniteSieve
open Rebate800Schedule (group State)
open Rebate800Initial (HardAgrees ordinaryHard_step ordinary_active)

set_option Elab.async false
set_option maxRecDepth 55000

private theorem runStep_hard {j : ℕ} {input output : PackedState} {plan : Plan}
    (accepted : runStep j input plan = some output) (known : HardAgrees j input.hardWords) :
    HardAgrees (j+1) output.hardWords := by
  unfold runStep at accepted
  split at accepted
  · contradiction
  · simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at accepted
    obtain ⟨hard,checked,high,highCheck,marks,markCheck,rfl⟩ := accepted
    exact ordinaryHard_step (ordinary_active j) known checked

private theorem runStepExtended_hard {j : ℕ} {input output : PackedState} {plan : Plan}
    (accepted : runStepExtended j input plan = some output) (known : HardAgrees j input.hardWords) :
    HardAgrees (j+1) output.hardWords := by
  unfold runStepExtended at accepted
  split at accepted
  · contradiction
  · simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at accepted
    obtain ⟨hard,checked,high,highCheck,extra,extraCheck,marks,markCheck,rfl⟩ := accepted
    exact ordinaryHard_step (ordinary_active j) known checked

private theorem runStepMixed_hard {j : ℕ} {input output : PackedState} {plan : Plan}
    (accepted : runStepMixed j input plan = some output) (known : HardAgrees j input.hardWords) :
    HardAgrees (j+1) output.hardWords := by
  unfold runStepMixed at accepted
  split at accepted
  · exact runStepExtended_hard accepted known
  · exact runStep_hard accepted known

private theorem runStepQuadratic_hard {j : ℕ} {input output : PackedState} {plan : QuadraticPlan}
    (accepted : runStepQuadratic j input plan = some output) (known : HardAgrees j input.hardWords) :
    HardAgrees (j+1) output.hardWords := by
  unfold runStepQuadratic at accepted
  split at accepted
  · contradiction
  · simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at accepted
    obtain ⟨hard,checked,high,highCheck,marks,markCheck,rfl⟩ := accepted
    exact ordinaryHard_step (ordinary_active j) known checked

private theorem runStepFullQuadratic_hard {j : ℕ} {input output : PackedState}
    {plan : FullQuadraticPlan}
    (accepted : runStepFullQuadratic j input plan = some output) (known : HardAgrees j input.hardWords) :
    HardAgrees (j+1) output.hardWords := by
  unfold runStepFullQuadratic at accepted
  split at accepted
  · contradiction
  · simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at accepted
    obtain ⟨hard,checked,high,highCheck,marks,markCheck,rfl⟩ := accepted
    exact ordinaryHard_step (ordinary_active j) known checked

private noncomputable def scanWith {PlanType : Type} (step : ℕ → PackedState → PlanType → Option PackedState)
    (reads : ℕ → PackedState → Bool) (j : ℕ) (input : PackedState) : List PlanType → Option PackedState
  | [] => some input
  | plan :: rest => do
    let output ← step j input plan
    if reads (j+1) output then scanWith step reads (j+1) output rest else none

private theorem scanWith_sound {PlanType : Type}
    {step : ℕ → PackedState → PlanType → Option PackedState}
    {P : ℕ → PackedState → Prop}
    (advance : ∀ {slot input output plan}, step slot input plan = some output →
      P slot input → P (slot+1) output)
    {j : ℕ} {input output : PackedState} {plans : List PlanType}
    {reads : ℕ → PackedState → Bool}
    (accepted : scanWith step reads j input plans = some output)
    (known : P j input) :
    P (j+plans.length) output ∧
      ∀ k, j < k → k ≤ j+plans.length → ∃ p, P k p ∧ reads k p = true := by
  induction plans generalizing j input with
  | nil =>
    obtain rfl : input = output := Option.some.inj accepted
    refine ⟨by simpa using known,?_⟩
    intro k lower upper
    simp only [List.length_nil, Nat.add_zero] at upper
    omega
  | cons plan rest ih =>
    obtain ⟨next,transition,continued⟩ := Option.bind_eq_some_iff.mp accepted
    split at continued
    next read =>
      have advanced := advance transition known
      obtain ⟨final,observed⟩ := ih continued advanced
      refine ⟨by simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1 rest.length] using final,?_⟩
      intro k lower upper
      by_cases first : k = j+1
      · subst k
        exact ⟨next,advanced,read⟩
      · simp only [List.length_cons] at upper
        exact observed k (by omega) (by omega)
    · contradiction

private theorem scanReads_as_scanWith (reads : ℕ → PackedState → Bool) (j : ℕ)
    (input : PackedState) (plans : List Plan) :
    scanReads reads j input plans = scanWith runStep reads j input plans := by
  induction plans generalizing j input with
  | nil => rfl
  | cons plan plans ih => simp only [scanReads, scanWith, ih]

theorem scanReads_sound_and_hard {j n A lo hi : ℕ} {input output : PackedState}
    {plans : List Plan} {reads : ℕ → PackedState → Bool}
    (accepted : scanReads reads j input plans = some output)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n) (scope : hi ≤ 31296)
    (side : A = n^2 ∨ A = n*(n+1)) (known : State n A lo j input.read)
    (hard : HardAgrees j input.hardWords) :
    (State n A lo (j+plans.length) output.read ∧ HardAgrees (j+plans.length) output.hardWords) ∧
      ∀ k, j < k → k ≤ j+plans.length → ∃ p,
        (State n A lo k p.read ∧ HardAgrees k p.hardWords) ∧ reads k p = true := by
  rw [scanReads_as_scanWith] at accepted
  exact scanWith_sound (P:=fun slot p => State n A lo slot p.read ∧ HardAgrees slot p.hardWords)
    (fun checked prior => ⟨runStep_sound checked large fits band scope side prior.1,
      runStep_hard checked prior.2⟩) accepted ⟨known,hard⟩

open private runStepMixed_sound from OppermannP2.HalfTerminalQuadraticOrdinaryPackedExtendedScan

private theorem scanReadsMixed_as_scanWith (reads : ℕ → PackedState → Bool) (j : ℕ)
    (input : PackedState) (plans : List Plan) :
    scanReadsMixed reads j input plans = scanWith runStepMixed reads j input plans := by
  induction plans generalizing j input with
  | nil => rfl
  | cons plan plans ih => simp only [scanReadsMixed, scanWith, ih]

theorem scanReadsMixed_sound_and_hard {j n A lo hi : ℕ} {input output : PackedState}
    {plans : List Plan} {reads : ℕ → PackedState → Bool}
    (accepted : scanReadsMixed reads j input plans = some output)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n) (scope : hi ≤ 31296)
    (side : A = n^2 ∨ A = n*(n+1)) (known : State n A lo j input.read)
    (hard : HardAgrees j input.hardWords) :
    (State n A lo (j+plans.length) output.read ∧ HardAgrees (j+plans.length) output.hardWords) ∧
      ∀ k, j < k → k ≤ j+plans.length → ∃ p,
        (State n A lo k p.read ∧ HardAgrees k p.hardWords) ∧ reads k p = true := by
  rw [scanReadsMixed_as_scanWith] at accepted
  exact scanWith_sound (P:=fun slot p => State n A lo slot p.read ∧ HardAgrees slot p.hardWords)
    (fun checked prior => ⟨runStepMixed_sound checked large fits band scope side prior.1,
      runStepMixed_hard checked prior.2⟩) accepted ⟨known,hard⟩

private theorem scanReadsQuadratic_as_scanWith (reads : ℕ → PackedState → Bool) (j : ℕ)
    (input : PackedState) (plans : List QuadraticPlan) :
    scanReadsQuadratic reads j input plans = scanWith runStepQuadratic reads j input plans := by
  induction plans generalizing j input with
  | nil => rfl
  | cons plan plans ih => simp only [scanReadsQuadratic, scanWith, ih]

theorem scanReadsQuadratic_sound_and_hard {j n A lo hi : ℕ} {input output : PackedState}
    {plans : List QuadraticPlan} {reads : ℕ → PackedState → Bool}
    (accepted : scanReadsQuadratic reads j input plans = some output)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n) (scope : hi ≤ 31296)
    (side : A = n^2 ∨ A = n*(n+1)) (known : State n A lo j input.read)
    (hard : HardAgrees j input.hardWords) :
    (State n A lo (j+plans.length) output.read ∧ HardAgrees (j+plans.length) output.hardWords) ∧
      ∀ k, j < k → k ≤ j+plans.length → ∃ p,
        (State n A lo k p.read ∧ HardAgrees k p.hardWords) ∧ reads k p = true := by
  rw [scanReadsQuadratic_as_scanWith] at accepted
  exact scanWith_sound (P:=fun slot p => State n A lo slot p.read ∧ HardAgrees slot p.hardWords)
    (fun checked prior => ⟨runStepQuadratic_sound checked large fits band scope side prior.1,
      runStepQuadratic_hard checked prior.2⟩) accepted ⟨known,hard⟩

private theorem scanReadsFullQuadratic_as_scanWith (reads : ℕ → PackedState → Bool) (j : ℕ)
    (input : PackedState) (plans : List FullQuadraticPlan) :
    scanReadsFullQuadratic reads j input plans = scanWith runStepFullQuadratic reads j input plans := by
  induction plans generalizing j input with
  | nil => rfl
  | cons plan plans ih => simp only [scanReadsFullQuadratic, scanWith, ih]

theorem scanReadsFullQuadratic_sound_and_hard {j n A lo hi : ℕ} {input output : PackedState}
    {plans : List FullQuadraticPlan} {reads : ℕ → PackedState → Bool}
    (accepted : scanReadsFullQuadratic reads j input plans = some output)
    (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n) (scope : hi ≤ 31296)
    (side : A = n^2 ∨ A = n*(n+1)) (known : State n A lo j input.read)
    (hard : HardAgrees j input.hardWords) :
    (State n A lo (j+plans.length) output.read ∧ HardAgrees (j+plans.length) output.hardWords) ∧
      ∀ k, j < k → k ≤ j+plans.length → ∃ p,
        (State n A lo k p.read ∧ HardAgrees k p.hardWords) ∧ reads k p = true := by
  rw [scanReadsFullQuadratic_as_scanWith] at accepted
  exact scanWith_sound (P:=fun slot p => State n A lo slot p.read ∧ HardAgrees slot p.hardWords)
    (fun checked prior => ⟨runStepFullQuadratic_sound checked large fits band scope side prior.1,
      runStepFullQuadratic_hard checked prior.2⟩) accepted ⟨known,hard⟩

theorem scanReads_hard {j : ℕ} {input output : PackedState}
    {plans : List Plan} {reads : ℕ → PackedState → Bool}
    (accepted : scanReads reads j input plans = some output)
    (hard : HardAgrees j input.hardWords) : HardAgrees (j+plans.length) output.hardWords := by
  rw [scanReads_as_scanWith] at accepted
  exact (scanWith_sound (P:=fun slot p => HardAgrees slot p.hardWords)
    (fun checked prior => runStep_hard checked prior) accepted hard).1

theorem scanReadsMixed_hard {j : ℕ} {input output : PackedState}
    {plans : List Plan} {reads : ℕ → PackedState → Bool}
    (accepted : scanReadsMixed reads j input plans = some output)
    (hard : HardAgrees j input.hardWords) : HardAgrees (j+plans.length) output.hardWords := by
  rw [scanReadsMixed_as_scanWith] at accepted
  exact (scanWith_sound (P:=fun slot p => HardAgrees slot p.hardWords)
    (fun checked prior => runStepMixed_hard checked prior) accepted hard).1

theorem scanReadsQuadratic_hard {j : ℕ} {input output : PackedState}
    {plans : List QuadraticPlan} {reads : ℕ → PackedState → Bool}
    (accepted : scanReadsQuadratic reads j input plans = some output)
    (hard : HardAgrees j input.hardWords) : HardAgrees (j+plans.length) output.hardWords := by
  rw [scanReadsQuadratic_as_scanWith] at accepted
  exact (scanWith_sound (P:=fun slot p => HardAgrees slot p.hardWords)
    (fun checked prior => runStepQuadratic_hard checked prior) accepted hard).1

theorem scanReadsFullQuadratic_hard {j : ℕ} {input output : PackedState}
    {plans : List FullQuadraticPlan} {reads : ℕ → PackedState → Bool}
    (accepted : scanReadsFullQuadratic reads j input plans = some output)
    (hard : HardAgrees j input.hardWords) : HardAgrees (j+plans.length) output.hardWords := by
  rw [scanReadsFullQuadratic_as_scanWith] at accepted
  exact (scanWith_sound (P:=fun slot p => HardAgrees slot p.hardWords)
    (fun checked prior => runStepFullQuadratic_hard checked prior) accepted hard).1

end OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns
