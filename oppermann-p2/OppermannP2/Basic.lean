import Mathlib

namespace OppermannP2

def IsP2 (m : ℕ) : Prop :=
  m.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ m = p * q

def HoldsAt (n : ℕ) : Prop :=
  (∃ m : ℕ, n ^ 2 < m ∧ m < n * (n + 1) ∧ IsP2 m) ∧
    ∃ m : ℕ, n * (n + 1) < m ∧ m < (n + 1) ^ 2 ∧ IsP2 m

def Target : Prop := ∀ n : ℕ, 2 ≤ n → HoldsAt n

/-- Both half-intervals are inside a pair of consecutive squares. -/
theorem nested_endpoints (n : ℕ) : n ^ 2 ≤ n * (n + 1) ∧
    n * (n + 1) < (n + 1) ^ 2 := by
  constructor <;> nlinarith

theorem factors_ne_of_between_squares {n p q : ℕ}
    (lower : n ^ 2 < p * q) (upper : p * q < (n + 1) ^ 2) : p ≠ q := by
  intro h
  subst q
  by_cases le : p ≤ n
  · exact (not_lt_of_ge (by simpa [pow_two] using Nat.mul_le_mul le le)) lower
  · have le' : n + 1 ≤ p := by omega
    exact (not_lt_of_ge (by simpa [pow_two] using Nat.mul_le_mul le' le')) upper

end OppermannP2
