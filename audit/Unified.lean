import OppermannP2.Analytic.VerifiedTarget
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Check the public theorem, both finite count bounds and the high-window count. -/

namespace OppermannPaper

open Finset Lean Elab Command
open scoped Classical

set_option exponentiation.threshold 45000

def IsP2 (m : ℕ) : Prop :=
  Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧ m = p * q

theorem each_half :
    ∀ n : ℕ, 2 ≤ n →
      (∃ m : ℕ, n ^ 2 < m ∧ m < n * (n + 1) ∧ IsP2 m) ∧
      (∃ m : ℕ, n * (n + 1) < m ∧ m < (n + 1) ^ 2 ∧ IsP2 m) :=
  OppermannP2.oppermann_p2

noncomputable def count (a b : ℕ) : ℕ :=
  ((Ioo a b).filter IsP2).card

private theorem to_ceil {n d k : ℕ} (positive : 0 < d)
    (h : 2 * (n / 2) ≤ d * k) : ⌈((2 * (n / 2) : ℕ) : ℝ) / d⌉₊ ≤ k := by
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ (by exact_mod_cast positive)).mpr
  exact_mod_cast (h.trans_eq (Nat.mul_comm _ _))

theorem initial_count {n : ℕ} (hn : 2 ≤ n) (height : n ^ 2 + 2 * n < 2 ^ 78) :
    ⌈((2 * (n / 2) : ℕ) : ℝ) / 32000⌉₊ ≤ count (n ^ 2) (n * (n + 1)) ∧
    ⌈((2 * (n / 2) : ℕ) : ℝ) / 32000⌉₊ ≤ count (n * (n + 1)) ((n + 1) ^ 2) := by
  have nextSquare : (n + 1) ^ 2 ≤ 2 ^ 78 := by
    rw [show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring]
    exact Nat.succ_le_of_lt height
  have score : (n + 1) ^ 128 ≤ 2 ^ 4992 := by
    simpa only [← pow_mul] using Nat.pow_le_pow_left nextSquare 64
  obtain ⟨left, right⟩ := OppermannP2.HalfTerminalFive.counts_before_transition hn score
  exact ⟨to_ceil (by decide) left, to_ceil (by decide) right⟩

theorem transition_count {n : ℕ} (lo : 2 ^ 78 ≤ n ^ 2 + 2 * n) (hi : n ^ 2 + 2 * n < 2 ^ 489) :
    ⌈((2 * (n / 2) : ℕ) : ℝ) / 3421467⌉₊ ≤ count (n ^ 2) (n * (n + 1)) ∧
    ⌈((2 * (n / 2) : ℕ) : ℝ) / 3421467⌉₊ ≤ count (n * (n + 1)) ((n + 1) ^ 2) := by
  obtain ⟨left, right⟩ := OppermannP2.spacedSix_count lo hi
  exact ⟨to_ceil (by decide) left, to_ceil (by decide) right⟩

private abbrev X (n : ℕ) : ℝ := ((n ^ 2 + 2 * n : ℕ) : ℝ)

def IsRoughP2 (n m : ℕ) : Prop :=
  IsP2 m ∧ ∀ p : ℕ, Nat.Prime p → p ∣ m → Real.exp ((31 / 250 : ℝ) * Real.log (X n)) ≤ p

theorem rough_windows {n A B : ℕ} (hn : 2 ≤ n)
    (ha : n ^ 2 ≤ A) (hab : A < B) (hb : B ≤ n ^ 2 + 2 * n)
    (height : 1000 ≤ Real.log (X n))
    (length : 0.99 * Real.sqrt (X n) ≤ ((B - A : ℕ) : ℝ)) :
    ((B - A : ℕ) : ℝ) / (425 * Real.log (X n)) <
      (((Ioo A B).filter (IsRoughP2 n)).card : ℝ) :=
  OppermannP2.HeadTailVerified.rough_count_at hn ha hab hb height length

run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in #[`OppermannP2.oppermann_p2, `OppermannPaper.each_half, `OppermannPaper.initial_count,
      `OppermannPaper.transition_count, `OppermannPaper.rough_windows] do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "unexpected axiom {axiomName} in {name}"
    logInfo m!"{name} depends on axioms {axioms.toList}"
  let target := ``OppermannP2.oppermann_p2
  let some proof := (← getConstInfo target).value? (allowOpaque := true)
    | throwError "missing proof body for {target}"
  let used := proof.getUsedConstantsAsSet
  for dependency in #[``OppermannP2.HalfTerminalFive.counts_before_transition,
      ``OppermannP2.spacedSix_holdsAt, ``OppermannP2.HeadTailVerified.holdsAt] do
    unless used.contains dependency do
      throwError "missing direct proof dependency {target} → {dependency}"

#check (OppermannP2.oppermann_p2 : OppermannP2.Target)
#check each_half
#check initial_count
#check transition_count
#check rough_windows

end OppermannPaper
