module

public import Mathlib.Data.Nat.Factors

@[expose] public section

namespace LegendreP2

/-- A prime or a product of two primes, with multiplicity allowed. -/
def P2 (m : ℕ) : Prop :=
  Nat.Prime m ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ m = p * q

def InSquare (n : ℕ) : Prop :=
  ∃ m : ℕ, n ^ 2 < m ∧ m < (n + 1) ^ 2 ∧ P2 m

/-- The precise universal statement proposed in the manuscript. -/
def SquareP2Statement : Prop := ∀ n : ℕ, 1 ≤ n → InSquare n

end LegendreP2
