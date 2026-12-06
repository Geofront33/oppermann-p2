import OppermannP2.Analytic.ScoreSieveAverage

/-! A discrepancy bound for each allowed score assignment transports
to the soft sieve. The harmonic side can use its independent recursive
formula, while the spatial bound uses the physical hard supports. -/

namespace OppermannP2.ScoreSieveAverage

open Finset
open scoped BigOperators

noncomputable section

theorem soft_brackets {law : Law} {primes : List ℕ}
    (mass : NormalizedOn law primes) (distinct : primes.Nodup)
    (nonneg : ∀ p ∈ primes, ∀ entry ∈ law p, 0 ≤ entry.2)
    (charge : ℕ → ℤ) (weight : ℕ → ℝ) (budget : ℤ)
    (bounds : ∀ p ∈ primes, 0 ≤ weight p ∧ weight p ≤ 1) :
    soft law charge weight budget false primes ≤ density weight primes ∧
      density weight primes ≤ soft law charge weight budget true primes := by
  rw [← average_hard_eq_soft distinct mass, ← average_hard_eq_soft distinct mass,
    ← average_const mass (density weight primes)]
  constructor
  · apply average_mono distinct nonneg
    intro c _
    exact (LegendreP2.NestedWeights.brackets (fun s p => s - charge p)
      (fun s p => c p < s) weight budget primes bounds).1
  · apply average_mono distinct nonneg
    intro c _
    exact (LegendreP2.NestedWeights.brackets (fun s p => s - charge p)
      (fun s p => c p < s) weight budget primes bounds).2

private theorem average_abs_le {law : Law} {primes : List ℕ}
    (mass : NormalizedOn law primes) (distinct : primes.Nodup)
    (nonneg : ∀ p ∈ primes, ∀ entry ∈ law p, 0 ≤ entry.2)
    {f : (ℕ → ℤ) → ℝ} {error : ℝ}
    (bound : ∀ c, (∀ p ∈ primes, ∃ w > 0, (c p, w) ∈ law p) → |f c| ≤ error) :
    |average law primes f| ≤ error := by
  rw [abs_le]
  constructor
  · rw [← average_const mass (-error)]
    exact average_mono distinct nonneg (fun c h => (abs_le.mp (bound c h)).1)
  · rw [← average_const mass error]
    exact average_mono distinct nonneg (fun c h => (abs_le.mp (bound c h)).2)

/-- Simultaneously average the lattice count and the harmonic value.
No numerical evaluation over terminal-score assignments occurs. -/
theorem transport_discrepancy {ι : Type*} {law : Law} {primes : List ℕ}
    (mass : NormalizedOn law primes) (distinct : primes.Nodup)
    (nonneg : ∀ p ∈ primes, ∀ entry ∈ law p, 0 ≤ entry.2)
    (indices : Finset ι) (window : ι → ℝ)
    (physicalWeight : ι → ℕ → ℝ) (densityWeight : ℕ → ℝ)
    (charge : ℕ → ℤ) (budget : ℤ) (tested : Bool) (windowMass error : ℝ)
    (hard_bound : ∀ c, (∀ p ∈ primes, ∃ w > 0, (c p, w) ∈ law p) →
      |(∑ i ∈ indices, window i * hard c charge (physicalWeight i) budget tested primes) -
        windowMass * hard c charge densityWeight budget tested primes| ≤ error) :
    |(∑ i ∈ indices, window i * soft law charge (physicalWeight i) budget tested primes) -
      windowMass * soft law charge densityWeight budget tested primes| ≤ error := by
  have h := average_abs_le mass distinct nonneg hard_bound
  rw [average_sub, average_sum mass, average_mul, average_hard_eq_soft distinct mass] at h
  simpa only [average_mul, average_hard_eq_soft distinct mass] using h

#print axioms soft_brackets
#print axioms transport_discrepancy

end
end OppermannP2.ScoreSieveAverage
