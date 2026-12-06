import OppermannP2.Analytic.FourRegimeTarget
import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms

open Lean Elab Command

private def Admissible (m : ℕ) : Prop :=
  Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧ m = p * q

example : ∀ n : ℕ, 2 ≤ n →
    (∃ m : ℕ, n ^ 2 < m ∧ m < n * (n + 1) ∧ Admissible m) ∧
    (∃ m : ℕ, n * (n + 1) < m ∧ m < (n + 1) ^ 2 ∧ Admissible m) :=
  OppermannP2.oppermann_p2_four_regimes

run_cmd do
  let target := ``OppermannP2.oppermann_p2_four_regimes
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for ax in ← collectAxioms target do
    unless allowed.contains ax do
      throwError "unexpected axiom {ax}"
  let some proof := (← getConstInfo target).value? (allowOpaque := true)
    | throwError "missing proof body"
  let used := proof.getUsedConstantsAsSet
  for theoremName in #[``OppermannP2.InitialCertificate.through549755813888,
      ``OppermannP2.spacedSix_holdsAt, ``OppermannP2.HeadTailVerified.holdsAt] do
    unless used.contains theoremName do
      throwError "missing proof dependency {theoremName}"
  let loaded := (← getEnv).header.moduleNames
  for retired in #[`SpacedInitialCounts, `FullLow, `EarlyCoverage] do
    if loaded.contains retired then
      throwError "old initial sieve still loaded through {retired}"
  logInfo m!"Exact theorem, direct dependencies, excluded low-sieve modules, and axiom whitelist passed."
