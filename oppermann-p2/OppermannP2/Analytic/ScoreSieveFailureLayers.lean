import OppermannP2.Analytic.ScoreSieveAverage
import Mathlib.Tactic.Linarith

/-! First-failure layers for the averaged sieve. Index zero counts a
failure at the first selected prime. The layer recurrence has the same
two parities as the continuous linear sieve. -/

namespace OppermannP2.ScoreSieveAverage

open Finset
open scoped BigOperators

noncomputable section

def failureLayer (law : Law) (charge : ℕ → ℤ) (weight : ℕ → ℝ) :
    ℤ → Bool → List ℕ → ℕ → ℝ
  | _, _, [], _ => 0
  | budget, tested, p :: ps, 0 =>
    failureLayer law charge weight budget tested ps 0 +
      weight p * (1 - passProbability law budget tested p) * density weight ps
  | budget, tested, p :: ps, k+1 =>
    failureLayer law charge weight budget tested ps (k+1) +
      weight p * passProbability law budget tested p *
        failureLayer law charge weight (budget - charge p) (!tested) ps k

theorem failureLayer_zero {law : Law} {charge : ℕ → ℤ} {weight : ℕ → ℝ}
    {budget : ℤ} {tested : Bool} {primes : List ℕ} {k : ℕ} (bound : primes.length ≤ k) :
    failureLayer law charge weight budget tested primes k = 0 := by
  induction primes generalizing budget tested k with
  | nil => simp [failureLayer]
  | cons p ps ih =>
    cases k with
    | zero => simp at bound
    | succ k =>
      have shorter : ps.length ≤ k := by simpa using bound
      simp only [failureLayer, ih (shorter.trans k.le_succ), ih shorter, mul_zero, add_zero]

theorem correction_eq_sum_layers (law : Law) (charge : ℕ → ℤ) (weight : ℕ → ℝ)
    (budget : ℤ) (tested : Bool) (primes : List ℕ) :
    correction law charge weight budget tested primes =
      ∑ k ∈ range primes.length, failureLayer law charge weight budget tested primes k := by
  induction primes generalizing budget tested with
  | nil => simp [correction]
  | cons p ps ih =>
    let skip := failureLayer law charge weight budget tested ps
    let take := failureLayer law charge weight (budget - charge p) (!tested) ps
    let pass := passProbability law budget tested p
    have skippedSum :
        (∑ k ∈ range ps.length, skip (k+1)) + skip 0 = ∑ k ∈ range ps.length, skip k := by
      rw [← sum_range_succ', sum_range_succ]
      have zero : skip ps.length = 0 := failureLayer_zero le_rfl
      rw [zero, add_zero]
    rw [List.length_cons, sum_range_succ']
    simp only [failureLayer, sum_add_distrib, ← mul_sum, correction, ih]
    change (∑ k ∈ range ps.length, skip k) +
        weight p * ((1 - pass) * density weight ps + pass * ∑ k ∈ range ps.length, take k) =
      ((∑ k ∈ range ps.length, skip (k+1)) +
        weight p * pass * ∑ k ∈ range ps.length, take k) +
        (skip 0 + weight p * (1 - pass) * density weight ps)
    nlinarith only [skippedSum]

theorem failureLayer_wrong_parity {law : Law} {charge : ℕ → ℤ} {weight : ℕ → ℝ}
    {budget : ℤ} {tested : Bool} {primes : List ℕ} {k : ℕ}
    (mass : NormalizedOn law primes) (wrong : tested ≠ decide (k%2=0)) :
    failureLayer law charge weight budget tested primes k = 0 := by
  induction primes generalizing budget tested k with
  | nil => simp [failureLayer]
  | cons p ps ih =>
    have tail : NormalizedOn law ps := fun q hq => mass q (List.mem_cons_of_mem _ hq)
    cases k with
    | zero =>
      have unchecked : tested = false := by cases tested <;> simp_all
      subst tested
      simp only [failureLayer, ih tail wrong, passProbability_unchecked _ _ (mass p List.mem_cons_self),
        sub_self, mul_zero, zero_mul, add_zero]
    | succ k =>
      have flips : (!decide ((k+1)%2=0)) = decide (k%2=0) := by
        by_cases even : k%2=0
        · simp [even, show ¬ ((k+1)%2=0) by omega]
        · simp [even, show (k+1)%2=0 by omega]
      have child : (!tested) ≠ decide (k%2=0) := by
        intro eq
        exact wrong (by simpa only [Bool.not_not] using congrArg Bool.not (eq.trans flips.symm))
      simp only [failureLayer, ih tail wrong, ih tail child, mul_zero, add_zero]

#print axioms correction_eq_sum_layers
#print axioms failureLayer_wrong_parity

end
end OppermannP2.ScoreSieveAverage
