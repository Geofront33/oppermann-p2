import OppermannP2.Analytic.Stock64BridgeCounts
import Lean.Util.CollectAxioms

/-! Tie the literal mathematical statements of the paper to the release's checked declarations. -/

namespace OppermannPaperV1

open Finset Lean Elab Command
open scoped Classical

/-- The class of integers counted in the paper. -/
def IsP2 (m : ℕ) : Prop :=
  Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧ m = p * q

/-- Theorem 1.1 in the manuscript. -/
theorem each_half :
    ∀ n : ℕ, 2 ≤ n →
      (∃ m : ℕ, n ^ 2 < m ∧ m < n * (n + 1) ∧ IsP2 m) ∧
      (∃ m : ℕ, n * (n + 1) < m ∧ m < (n + 1) ^ 2 ∧ IsP2 m) :=
  OppermannP2.oppermann_p2_stock64

private theorem score_equivalence (lower upper n : ℕ) :
    ((lower : ℝ) ≤ 128 * Real.logb 2 ((n : ℝ) + 1) ∧
      128 * Real.logb 2 ((n : ℝ) + 1) ≤ upper) ↔
    (2 ^ lower ≤ (n + 1) ^ 128 ∧ (n + 1) ^ 128 ≤ 2 ^ upper) := by
  have two : (1 : ℝ) < 2 := by norm_num
  have positive : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have lowerReal : (lower : ℝ) ≤ 128 * Real.logb 2 ((n : ℝ) + 1) ↔
      (2 : ℝ) ^ lower ≤ ((n : ℝ) + 1) ^ (128 : ℕ) := by
    simpa only [Real.logb_pow, Real.logb_self_eq_one two, mul_one, Nat.cast_ofNat] using
      (Real.logb_le_logb two (pow_pos (by norm_num : (0 : ℝ) < 2) lower) (pow_pos positive 128))
  have upperReal : 128 * Real.logb 2 ((n : ℝ) + 1) ≤ upper ↔
      ((n : ℝ) + 1) ^ (128 : ℕ) ≤ (2 : ℝ) ^ upper := by
    simpa only [Real.logb_pow, Real.logb_self_eq_one two, mul_one, Nat.cast_ofNat] using
      (Real.logb_le_logb two (pow_pos positive 128) (pow_pos (by norm_num : (0 : ℝ) < 2) upper))
  constructor
  · rintro ⟨low, high⟩
    exact ⟨by exact_mod_cast lowerReal.mp low, by exact_mod_cast upperReal.mp high⟩
  · rintro ⟨low, high⟩
    exact ⟨lowerReal.mpr (by exact_mod_cast low), upperReal.mpr (by exact_mod_cast high)⟩

/-- The number of admissible integers strictly between two integral endpoints. -/
noncomputable def count (a b : ℕ) : ℕ :=
  ((Ioo a b).filter IsP2).card

private theorem count_eq (a b : ℕ) :
    count a b = ((Ioo a b).filter OppermannP2.IsP2).card := by
  unfold count
  congr 1

/-- The integer ceiling in the corollary to the finite bridge. -/
noncomputable def countFloor (n : ℕ) : ℕ :=
  ⌈6501992 * (2 * (↑(n / 2) : ℝ)) / (2 : ℝ) ^ (44 : ℕ)⌉₊

private theorem countFloor_le {n k : ℕ}
    (reserve : 6501992 * (2 * (n / 2)) ≤ 2 ^ 44 * k) :
    countFloor n ≤ k := by
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (44 : ℕ))).mpr
  have ordered := reserve.trans_eq (Nat.mul_comm _ _)
  exact_mod_cast ordered

/-- The finite-bridge corollary, with both score endpoints included. -/
theorem finite_bridge_count
    (n : ℕ) (_hn : 2 ≤ n)
    (band : 29504 ≤ 128 * Real.logb 2 ((n : ℝ) + 1) ∧
      128 * Real.logb 2 ((n : ℝ) + 1) ≤ 31296) :
    countFloor n ≤ count (n ^ 2) (n * (n + 1)) ∧
    countFloor n ≤ count (n * (n + 1)) ((n + 1) ^ 2) := by
  obtain ⟨left, right⟩ :=
    OppermannP2.stock64_bridge_wheel_count ((score_equivalence 29504 31296 n).mp band)
  have scale : 2 * LegendreP2.Grid.Q = 2 ^ 44 := by decide
  simp only [count_eq]
  exact
    ⟨countFloor_le (by simpa only [scale, OppermannP2.halfRadius] using left),
      countFloor_le (by simpa only [scale, OppermannP2.halfRadius] using right)⟩

end OppermannPaperV1

open Lean Elab Command

run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in #[`OppermannP2.oppermann_p2_stock64, `OppermannP2.stock64_bridge_wheel_count,
      `OppermannPaperV1.each_half, `OppermannPaperV1.finite_bridge_count] do
    let axioms ← collectAxioms name
    for dep in axioms do
      unless allowed.contains dep do
        throwError "unexpected axiom {dep} in {name}"
    logInfo m!"{name} depends on axioms {axioms.toList}"

#check OppermannPaperV1.each_half
#check OppermannPaperV1.finite_bridge_count
