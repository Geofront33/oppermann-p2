import LegendreP2.Bilinear
import Batteries.Tactic.OpenPrivate

/-! A monotone gate on the long axis restricts each covariance to a single
initial interval. The individual cutoffs and kernel may vary freely. -/

namespace OppermannP2.MonotoneGateCauchyAudit

open Finset LegendreP2.Bilinear
open scoped BigOperators ComplexConjugate
open private sum_cauchy from LegendreP2.Bilinear

/-- The intersection of two initial intervals is an initial interval. -/
theorem filter_cutoffs (M T c d : ℕ) :
    (Ico M T).filter (fun m => m < c ∧ m < d) = Ico M (min T (min c d)) := by
  ext m
  simp only [mem_filter, mem_Ico, lt_min_iff]
  tauto

/-- Exact covariance between two complex kernels weighted by initial-interval gates. -/
theorem gate_covariance (M T c d : ℕ) (b₁ b₂ : ℂ) (z₁ z₂ : ℕ → ℂ) :
    (∑ m ∈ Ico M T, (if m < c then b₁ * z₁ m else 0) *
        conj (if m < d then b₂ * z₂ m else 0)) =
      (b₁ * conj b₂) * ∑ m ∈ Ico M (min T (min c d)), z₁ m * conj (z₂ m) := by
  rw [← filter_cutoffs, sum_filter, mul_sum]
  apply sum_congr rfl
  intro m _
  by_cases hc : m < c <;> by_cases hd : m < d <;> simp [hc, hd, map_mul]
  ring

/-- One Cauchy expansion handles all frequencies with different long-axis
cutoffs. Each correlation retains the smaller of its two cutoffs. -/
theorem gate_cauchy {ι : Type*} {M T : ℕ} (I : Finset ℕ) (J : Finset ι)
    (support : I ⊆ Ico M T) (a : ℕ → ℂ) (b : ι → ℂ) (cutoff : ι → ℕ)
    (z : ℕ → ι → ℂ) :
    ‖∑ m ∈ I, a m * ∑ j ∈ J, if m < cutoff j then b j * z m j else 0‖ ^ 2 ≤
      (∑ m ∈ I, ‖a m‖ ^ 2) * ∑ j ∈ J, ∑ k ∈ J,
        ‖b j‖ * ‖b k‖ *
          ‖∑ m ∈ Ico M (min T (min (cutoff j) (cutoff k))), z m j * conj (z m k)‖ := by
  let v (m : ℕ) (j : ι) := if m < cutoff j then b j * z m j else 0
  change ‖∑ m ∈ I, a m * ∑ j ∈ J, v m j‖ ^ 2 ≤ _
  have sum_nonneg : 0 ≤ ∑ m ∈ I, ‖a m‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have extend : (∑ m ∈ I, ‖∑ j ∈ J, v m j‖ ^ 2) ≤
      ∑ m ∈ Ico M T, ‖∑ j ∈ J, v m j‖ ^ 2 :=
    sum_le_sum_of_subset_of_nonneg support fun _ _ _ => sq_nonneg _
  have corr (j k : ι) :
      (∑ m ∈ Ico M T, (v m j * conj (v m k)).re) ≤
        ‖b j‖ * ‖b k‖ *
          ‖∑ m ∈ Ico M (min T (min (cutoff j) (cutoff k))), z m j * conj (z m k)‖ := by
    rw [← Complex.re_sum]
    change (∑ m ∈ Ico M T, (if m < cutoff j then b j * z m j else 0) *
      conj (if m < cutoff k then b k * z m k else 0)).re ≤ _
    rw [gate_covariance]
    exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_mul, Complex.norm_conj])
  have corr_sum : (∑ m ∈ Ico M T, ‖∑ j ∈ J, v m j‖ ^ 2) ≤
      ∑ j ∈ J, ∑ k ∈ J, ‖b j‖ * ‖b k‖ *
        ‖∑ m ∈ Ico M (min T (min (cutoff j) (cutoff k))), z m j * conj (z m k)‖ := by
    simp_rw [complex_sq_sum]
    rw [Finset.sum_comm]
    have interchange (j : ι) : (∑ m ∈ Ico M T, ∑ k ∈ J, (v m j * conj (v m k)).re) =
        ∑ k ∈ J, ∑ m ∈ Ico M T, (v m j * conj (v m k)).re := Finset.sum_comm
    simp_rw [interchange]
    exact sum_le_sum fun j _ => sum_le_sum fun k _ => corr j k
  apply (sum_cauchy I a (fun m => ∑ j ∈ J, v m j)).trans
  exact mul_le_mul_of_nonneg_left (extend.trans corr_sum) sum_nonneg

/-- Reciprocal phases reduce each covariance to one reciprocal phase
with the difference frequency and the smaller cutoff. -/
theorem phase_gate_cauchy {ι : Type*} {M T : ℕ} (I : Finset ℕ) (J : Finset ι)
    (support : I ⊆ Ico M T) (a : ℕ → ℂ) (b : ι → ℂ) (cutoff : ι → ℕ)
    (frequency : ι → ℝ) :
    ‖∑ m ∈ I, a m * ∑ j ∈ J, if m < cutoff j then b j * phase (frequency j / m) else 0‖ ^ 2 ≤
      (∑ m ∈ I, ‖a m‖ ^ 2) * ∑ j ∈ J, ∑ k ∈ J,
        ‖b j‖ * ‖b k‖ *
          ‖∑ m ∈ Ico M (min T (min (cutoff j) (cutoff k))),
            phase ((frequency j - frequency k) / m)‖ := by
  have bound := gate_cauchy I J support a b cutoff (fun m j => phase (frequency j / m))
  simpa only [phase_difference, ← sub_div] using bound

/-- A downward-closed decidable gate on a finite interval has an integer
cutoff. Taking the upper endpoint also covers an empty interval. -/
theorem exists_cutoff {M T : ℕ} (gate : ℕ → Prop) [DecidablePred gate]
    (downward : ∀ i ∈ Ico M T, ∀ j ∈ Ico M T, i ≤ j → gate j → gate i) :
    ∃ c ≤ T, ∀ m ∈ Ico M T, gate m ↔ m < c := by
  let failures := (Ico M T).filter fun m => ¬gate m
  by_cases h : failures.Nonempty
  · let c := failures.min' h
    have hc : c ∈ failures := min'_mem failures h
    have hcRange := (mem_filter.mp hc).1
    have hcFail := (mem_filter.mp hc).2
    refine ⟨c, (mem_Ico.mp hcRange).2.le, fun m hm => ⟨?_, ?_⟩⟩
    · intro hmGate
      exact lt_of_not_ge fun hcm => hcFail (downward c hcRange m hm hcm hmGate)
    · intro hmc
      by_contra hmFail
      exact (not_lt_of_ge (min'_le failures m (mem_filter.mpr ⟨hm, hmFail⟩))) hmc
  · refine ⟨T, le_rfl, fun m hm => ⟨fun _ => (mem_Ico.mp hm).2, fun _ => ?_⟩⟩
    by_contra hmFail
    exact h ⟨m, mem_filter.mpr ⟨hm, hmFail⟩⟩

#print axioms gate_covariance
#print axioms gate_cauchy
#print axioms phase_gate_cauchy
#print axioms exists_cutoff

end OppermannP2.MonotoneGateCauchyAudit
