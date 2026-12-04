import OppermannP2.HalfTerminalQuadraticStockOldHeadProjection
import OppermannP2.HalfTerminalQuadraticStockContinuation

/-! Validate any packed head predicate using the existing stock transition receipts. -/

namespace OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns

noncomputable def PackedState.headWords (words : PackedState) : ℕ × ℕ :=
  (words.hardWords.a, words.marks 0 true)

theorem archivedHeadStep_checks {j : ℕ} {previous result : PackedState}
    {recipe : FullQuadraticPlan} (test : ℕ × ℕ → Bool)
    (accepted : runStepFullQuadratic j previous recipe = some result) :
    (archivedHeadStep j previous recipe).any test = test result.headWords := by
  rw [archivedHeadStep_of_run accepted, Option.any_some, PackedState.headWords]

end OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns

namespace OppermannP2.HalfTerminalQuadratic.StockContinuation

open OrdinaryPackedRuns
open Rebate800StageReads (AnchorSound CertifiedBlock)

def OldProjectedCovered (first last : ℕ) (observe : ℕ → ℕ × ℕ → Bool) : Prop :=
  ∀ {n A lo hi : ℕ}, 2^60 ≤ n → lo ≤ 33536 → InFiniteScore lo hi n → hi ≤ 31296 →
    A = n^2 ∨ A = n*(n+1) → ∀ slot, first < slot → slot ≤ last → ∃ words : PackedState,
      plan.State n A lo slot words.read ∧ observe slot words.headWords = true

def OldProjectedBlock (first last : ℕ) (prior out : PackedState) (observe : ℕ → ℕ × ℕ → Bool) : Prop :=
  AnchorSound first prior → OldProjectedCovered first last observe ∧ AnchorSound last out

theorem OldProjectedBlock.append {first middle last : ℕ} {a b c : PackedState}
    {observe : ℕ → ℕ × ℕ → Bool} (left : OldProjectedBlock first middle a b observe)
    (right : OldProjectedBlock middle last b c observe) : OldProjectedBlock first last a c observe := by
  intro anchor
  obtain ⟨early, fromMiddle⟩ := left anchor
  obtain ⟨later, finish⟩ := right fromMiddle
  refine ⟨?_, fun large fits band scope side => finish large fits band scope side⟩
  intro n A lo hi large fits band scope side slot low high
  by_cases earlySlot : slot ≤ middle
  · exact early large fits band scope side slot low earlySlot
  · exact later large fits band scope side slot (Nat.lt_of_not_ge earlySlot) high

theorem OldProjectedBlock.one {j guard : ℕ} {prior out : PackedState} {observe : ℕ → ℕ × ℕ → Bool}
    (canonical : CertifiedBlock guard j (j+1) prior out) (within : j+1 ≤ seam)
    (observed : observe (j+1) out.headWords = true) : OldProjectedBlock j (j+1) prior out observe := by
  intro anchor
  have finish : AnchorSound (j+1) out := fun large fits band scope side => (canonical anchor).2 large fits band scope side
  refine ⟨?_, fun large fits band scope side => finish large fits band scope side⟩
  intro n A lo hi large fits band scope side slot low high
  obtain rfl : slot = j+1 := by omega
  exact ⟨out, (state_iff_stock within).mpr (finish large fits band scope side), observed⟩

theorem OldProjectedBlock.two {j guard : ℕ} {prior out : PackedState} {observe : ℕ → ℕ × ℕ → Bool}
    {canonicalReads : ℕ → PackedState → Bool} {first second : FullQuadraticPlan}
    (canonical : CertifiedBlock guard j (j+2) prior out) (within : j+2 ≤ seam)
    (receipt : scanReadsFullQuadratic canonicalReads j prior [first,second] = some out)
    (middle : (archivedHeadStep j prior first).any (observe (j+1)) = true)
    (observed : observe (j+2) out.headWords = true) : OldProjectedBlock j (j+2) prior out observe := by
  intro anchor
  rw [scanReadsFullQuadratic] at receipt
  obtain ⟨step, computed, _⟩ := Option.bind_eq_some_iff.mp receipt
  rw [archivedHeadStep_checks _ computed] at middle
  have finish : AnchorSound (j+2) out := fun large fits band scope side => (canonical anchor).2 large fits band scope side
  refine ⟨?_, fun large fits band scope side => finish large fits band scope side⟩
  intro n A lo hi large fits band scope side slot low high
  by_cases equal : slot = j+1
  · subst slot
    have state := runStepFullQuadratic_sound computed large fits band scope side (anchor large fits band scope side)
    exact ⟨step, (state_iff_stock (by omega)).mpr state, middle⟩
  · obtain rfl : slot = j+2 := by omega
    exact ⟨out, (state_iff_stock within).mpr (finish large fits band scope side), observed⟩

#print axioms archivedHeadStep_checks
#print axioms OldProjectedBlock.two

end OppermannP2.HalfTerminalQuadratic.StockContinuation
