import OppermannP2.Analytic.FourRegimeTarget
import Lean.Util.CollectAxioms

/-! Match the two quantitative results in the four-regime manuscript. -/

namespace OppermannPaperAudit

open Finset Lean Elab Command
open scoped Classical

set_option exponentiation.threshold 45000

def IsP2 (m : ℕ) : Prop :=
  Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧ m = p * q

noncomputable def count (a b : ℕ) : ℕ :=
  ((Ioo a b).filter IsP2).card

private theorem toCeil {n d k : ℕ} (positive : 0 < d)
    (h : 2 * (n / 2) ≤ d * k) : ⌈((2 * (n / 2) : ℕ) : ℝ) / d⌉₊ ≤ k := by
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ (by exact_mod_cast positive)).mpr
  exact_mod_cast (h.trans_eq (Nat.mul_comm _ _))

theorem transitionCount {n : ℕ} (lo : 2 ^ 78 ≤ n ^ 2 + 2 * n) (hi : n ^ 2 + 2 * n < 2 ^ 489) :
    ⌈((2 * (n / 2) : ℕ) : ℝ) / 3421467⌉₊ ≤ count (n ^ 2) (n * (n + 1)) ∧
    ⌈((2 * (n / 2) : ℕ) : ℝ) / 3421467⌉₊ ≤ count (n * (n + 1)) ((n + 1) ^ 2) := by
  obtain ⟨left, right⟩ := OppermannP2.spacedSix_count lo hi
  exact ⟨toCeil (by decide) left, toCeil (by decide) right⟩

private abbrev X (n : ℕ) : ℝ := ((n ^ 2 + 2 * n : ℕ) : ℝ)

def IsRoughP2 (n m : ℕ) : Prop :=
  IsP2 m ∧ ∀ p : ℕ, Nat.Prime p → p ∣ m → (X n) ^ (31 / 250 : ℝ) ≤ (p : ℝ)

theorem roughWindows {n A B : ℕ} (hn : 2 ≤ n)
    (ha : n ^ 2 ≤ A) (hab : A < B) (hb : B ≤ n ^ 2 + 2 * n)
    (height : 1000 ≤ Real.log (X n))
    (length : 0.99 * Real.sqrt (X n) ≤ ((B - A : ℕ) : ℝ)) :
    ((B - A : ℕ) : ℝ) / (425 * Real.log (X n)) <
      (((Ioo A B).filter (IsRoughP2 n)).card : ℝ) := by
  have positiveN : 0 < n := by omega
  have positiveX : 0 < X n := by
    exact_mod_cast (show 0 < n ^ 2 + 2 * n by positivity)
  have threshold : (X n) ^ (31 / 250 : ℝ) =
      Real.exp ((31 / 250 : ℝ) * Real.log (X n)) := by
    rw [Real.rpow_def_of_pos positiveX, mul_comm]
  have same : IsRoughP2 n = OppermannP2.HeadTailVerified.IsRoughP2 n := by
    funext m
    change (IsP2 m ∧ ∀ p : ℕ, Nat.Prime p → p ∣ m → (X n) ^ (31 / 250 : ℝ) ≤ (p : ℝ)) =
      (IsP2 m ∧ ∀ p : ℕ, Nat.Prime p → p ∣ m → Real.exp ((31 / 250 : ℝ) * Real.log (X n)) ≤ (p : ℝ))
    rw [threshold]
  rw [same]
  exact OppermannP2.HeadTailVerified.rough_count_at hn ha hab hb height length

run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in #[``transitionCount, ``roughWindows] do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "unexpected axiom {axiomName} in {name}"
    logInfo m!"{name} depends on axioms {axioms.toList}"

end OppermannPaperAudit
