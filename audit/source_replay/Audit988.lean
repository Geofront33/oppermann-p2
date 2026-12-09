import FourRegimeVerified988
import Lean.Util.CollectAxioms

/-! Check the four claims against the source replay's existing proof entry. -/

namespace OppermannPaperAudit988

open Finset Lean Elab Command
open scoped Classical

set_option exponentiation.threshold 45000

def IsP2 (m : ℕ) : Prop :=
  Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧ m = p * q

theorem bothHalves : ∀ n : ℕ, 2 ≤ n →
    (∃ m : ℕ, n ^ 2 < m ∧ m < n * (n + 1) ∧ IsP2 m) ∧
    (∃ m : ℕ, n * (n + 1) < m ∧ m < (n + 1) ^ 2 ∧ IsP2 m) :=
  OppermannP2.FourRegimeVerified988.oppermann_p2

private abbrev referenceNat (n : ℕ) : ℕ := n ^ 2 + 2 * n

noncomputable def count (a b : ℕ) : ℕ := ((Ioo a b).filter IsP2).card

private def CountBound (divisor n : ℕ) : Prop :=
  ⌈((2 * (n / 2) : ℕ) : ℝ) / divisor⌉₊ ≤ count (n ^ 2) (n * (n + 1)) ∧
  ⌈((2 * (n / 2) : ℕ) : ℝ) / divisor⌉₊ ≤ count (n * (n + 1)) ((n + 1) ^ 2)

private theorem toCeil {n d k : ℕ} (positive : 0 < d)
    (h : 2 * (n / 2) ≤ d * k) : ⌈((2 * (n / 2) : ℕ) : ℝ) / d⌉₊ ≤ k := by
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ (by exact_mod_cast positive)).mpr
  exact_mod_cast (h.trans_eq (Nat.mul_comm _ _))

private theorem countBound {n divisor : ℕ} (positive : 0 < divisor)
    (actual : OppermannP2.HalfTerminalFive.TentCountAt divisor n) : CountBound divisor n :=
  ⟨toCeil positive actual.1, toCeil positive actual.2⟩

private theorem finiteScore {n : ℕ}
    (lo : 2 ^ 78 ≤ referenceNat n) (hi : referenceNat n < 2 ^ 524) :
    OppermannP2.InFiniteScore 4992 33536 n := by
  have square : (n + 1) ^ 2 = referenceNat n + 1 := by unfold referenceNat; ring
  have lower : (2 : ℕ) ^ 78 ≤ (n + 1) ^ 2 := by
    rw [square]
    exact lo.trans (Nat.le_succ _)
  have upper : (n + 1) ^ 2 ≤ (2 : ℕ) ^ 524 := by
    rwa [square, Nat.succ_le_iff]
  constructor
  · have score := Nat.pow_le_pow_left lower 64
    rw [← pow_mul, ← pow_mul] at score
    exact score
  · have score := Nat.pow_le_pow_left upper 64
    rw [← pow_mul, ← pow_mul] at score
    exact score

theorem finite78To524 {n : ℕ}
    (lo : 2 ^ 78 ≤ referenceNat n) (hi : referenceNat n < 2 ^ 524) :
    CountBound 3421467 n :=
  countBound (by decide) (OppermannP2.CoupledLattice.Packed.StoppedFinite524.counts (finiteScore lo hi))

theorem finite524To800 {n : ℕ}
    (lo : 2 ^ 524 ≤ referenceNat n) (hi : referenceNat n < 2 ^ 800) :
    CountBound 1411829 n :=
  countBound (by decide) (OppermannP2.FiniteFeeChord.Zero800.Fixed.count524To800 lo hi)

private abbrev reference (n : ℕ) : ℝ := (referenceNat n : ℝ)

def IsRoughP2 (n m : ℕ) : Prop :=
  IsP2 m ∧ ∀ p : ℕ, Nat.Prime p → p ∣ m → reference n ^ (31 / 250 : ℝ) ≤ (p : ℝ)

private theorem decayValue {x : ℝ} (positive : 0 < x) :
    (2 : ℝ) ^ (-(Real.log x / Real.log 2 - 988) / 50) =
      ((2 : ℝ) ^ (988 : ℕ) / x) ^ (1 / 50 : ℝ) := by
  have logTwo : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have numerator : 0 < (2 : ℝ) ^ (988 : ℕ) := by positivity
  have ratio := div_pos numerator positive
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos ratio, Real.log_div numerator.ne' positive.ne', Real.log_pow]
  congr 1
  field_simp [logTwo]
  ring

theorem roughWindows {n A B : ℕ} (hn : 2 ≤ n)
    (ha : n ^ 2 ≤ A) (hab : A < B) (hb : B ≤ referenceNat n)
    (height : 988 ≤ Real.log (reference n) / Real.log 2)
    (length : 0.99 * Real.sqrt (reference n) ≤ ((B - A : ℕ) : ℝ)) :
    (0.02293 - 0.02243 * ((2 : ℝ) ^ (988 : ℕ) / reference n) ^ (1 / 50 : ℝ)) *
      ((B - A : ℕ) : ℝ) / Real.log (reference n) <
      (((Ioo A B).filter (IsRoughP2 n)).card : ℝ) := by
  have positiveN : 0 < n := by omega
  have positive : 0 < reference n := by
    exact_mod_cast (show 0 < referenceNat n by unfold referenceNat; positivity)
  have cutoff : reference n ^ (31 / 250 : ℝ) =
      Real.exp ((31 / 250 : ℝ) * Real.log (reference n)) := by
    rw [Real.rpow_def_of_pos positive, mul_comm]
  have same : IsRoughP2 n = (fun m => OppermannP2.IsP2 m ∧
      ∀ p : ℕ, Nat.Prime p → p ∣ m → OppermannP2.TentTailCount.cutoff n ≤ (p : ℝ)) := by
    funext m
    change (IsP2 m ∧ ∀ p : ℕ, Nat.Prime p → p ∣ m → reference n ^ (31 / 250 : ℝ) ≤ (p : ℝ)) =
      (IsP2 m ∧ ∀ p : ℕ, Nat.Prime p → p ∣ m →
        Real.exp ((31 / 250 : ℝ) * Real.log (reference n)) ≤ (p : ℝ))
    rw [cutoff]
  have audited := OppermannP2.D9Count988.count_with_density_unconditional hn ha hab hb height length
  simp only [OppermannP2.D9Count988.density, OppermannP2.NearScalarNormalized988.nearDecay,
    OppermannP2.PrefixCrossedMomentsAudit.dyad, OppermannP2.TailHeight.height2,
    OppermannP2.TentTailCount.logReference,
    show OppermannP2.TentTailCount.reference n = reference n from rfl,
    decayValue positive] at audited
  refine lt_of_lt_of_eq audited ?_
  apply congrArg (fun s : Finset ℕ => (s.card : ℝ))
  ext m
  simp only [Finset.mem_filter, same]

run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in #[``bothHalves, ``finite78To524, ``finite524To800, ``roughWindows] do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "unexpected axiom {axiomName} in {name}"
    logInfo m!"{name} depends on axioms {axioms.toList}"

end OppermannPaperAudit988
