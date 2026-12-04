module

public import LegendreP2.Definitions
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace LegendreP2

theorem p2_iff_length {m : ℕ} (hm : 0 < m) :
    P2 m ↔ 1 ≤ m.primeFactorsList.length ∧ m.primeFactorsList.length ≤ 2 := by
  constructor
  · rintro (hp | ⟨p, q, hp, hq, rfl⟩)
    · simp [Nat.primeFactorsList_prime hp]
    · simp [(Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero).length_eq,
        Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq]
  · intro ⟨hl, hu⟩
    have hp := Nat.prod_primeFactorsList hm.ne'
    have hs := @Nat.prime_of_mem_primeFactorsList m
    generalize he : m.primeFactorsList = l at hl hu hp hs
    cases l with
    | nil => simp at hl
    | cons p ps =>
      cases ps with
      | nil =>
        exact Or.inl (by simpa [← hp] using hs (by simp : p ∈ [p]))
      | cons q qs =>
        cases qs with
        | nil =>
          exact Or.inr ⟨p, q, hs (by simp), hs (by simp), by simpa using hp.symm⟩
        | cons r rs => simp at hu

set_option exponentiation.threshold 1024 in
/-- This is the integer split used by the two volumes, with both analytic
    conclusions displayed explicitly as premises. -/
theorem of_two_ranges
    (finite : ∀ n : ℕ, 1 ≤ n → n + 1 ≤ 2 ^ 262 → InSquare n)
    (large : ∀ n : ℕ, 1 ≤ n → 2 ^ 524 ≤ n ^ 2 + 2 * n → InSquare n) :
    SquareP2Statement := by
  intro n hn
  by_cases h : n + 1 ≤ 2 ^ 262
  · exact finite n hn h
  · apply large n hn
    have hn' : 2 ^ 262 ≤ n := by omega
    have hs := Nat.mul_self_le_mul_self hn'
    rw [← pow_two, ← pow_mul] at hs
    exact hs.trans (by simp [pow_two])

/-- If the positive net mass exceeds the total allowed contribution of all
    other integers, some witness in the strict square interval has Ω ≤ 2. -/
theorem inSquare_of_mass {n : ℕ} (s : Finset ℕ) (w err : ℕ → ℝ)
    (inside : ∀ m ∈ s, n ^ 2 < m ∧ m < (n + 1) ^ 2)
    (bad : ∀ m ∈ s, 2 < m.primeFactorsList.length → w m ≤ err m)
    (positive : ∑ m ∈ s, err m < ∑ m ∈ s, w m)
    (hn : 1 ≤ n) : InSquare n := by
  by_contra h
  apply (not_lt_of_ge (Finset.sum_le_sum (s := s) (f := w) (g := err) ?_)) positive
  intro m hm
  obtain ⟨lo, hi⟩ := inside m hm
  have hone : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
  have hm1 : 1 < m := lt_of_le_of_lt hone lo
  apply bad m hm
  by_contra! hlen
  have hne : m.primeFactorsList ≠ [] := by
    intro he
    have he' := Nat.prod_primeFactorsList (by omega : m ≠ 0)
    simp [he] at he'
    omega
  exact h ⟨m, lo, hi, (p2_iff_length (by omega)).2
    ⟨List.length_pos_iff.mpr hne, hlen⟩⟩

end LegendreP2
