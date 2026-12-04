import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Discrete layer cake for weighted lag counts with an additive counting error. -/

namespace OppermannP2.BrunLag

open MeasureTheory Set
open scoped BigOperators

private noncomputable def cutoff (u : ℝ) : ℝ → ℝ :=
  (Ioc 0 u).indicator (fun _ ↦ 1)

private theorem integrable_cutoff (u : ℝ) : Integrable (cutoff u) := by
  apply (integrable_indicator_iff measurableSet_Ioc).mpr
  exact integrableOn_const (by simp [Real.volume_Ioc])

private theorem integral_cutoff {u : ℝ} (hu : 0 ≤ u) :
    (∫ t, cutoff u t) = u := by
  simp [cutoff, integral_indicator_const, Real.volume_real_Ioc_of_le hu]

private theorem count_cutoff {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    {t : ℝ} (ht : 0 < t) :
    ∑ k ∈ s, cutoff (w k) t = ((s.filter (fun k ↦ t ≤ w k)).card : ℝ) := by
  rw [← Finset.sum_boole]
  simp [cutoff, ht, Set.indicator_apply]

/-- An additive error in the superlevel count contributes that error times the
height of the weight. The result applies even when the underlying set is sparse. -/
theorem weighted_count_le {ι : Type*} (s a : Finset ι) (w : ι → ℝ)
    {α β M : ℝ} (hM : 0 ≤ M)
    (hs : ∀ k ∈ s, 0 ≤ w k ∧ w k ≤ M) (ha : ∀ k ∈ a, 0 ≤ w k ∧ w k ≤ M)
    (hcount : ∀ t ∈ Ioc (0 : ℝ) M,
      ((a.filter (fun k ↦ t ≤ w k)).card : ℝ) ≤
        α * ((s.filter (fun k ↦ t ≤ w k)).card : ℝ) + β) :
    ∑ k ∈ a, w k ≤ α * (∑ k ∈ s, w k) + β * M := by
  classical
  have sum_integrable (b : Finset ι) : Integrable (fun t ↦ ∑ k ∈ b, cutoff (w k) t) :=
    integrable_finsetSum b fun k _ ↦ integrable_cutoff (w k)
  have sum_integral (b : Finset ι) (hb : ∀ k ∈ b, 0 ≤ w k) :
      (∫ t, ∑ k ∈ b, cutoff (w k) t) = ∑ k ∈ b, w k := by
    rw [integral_finsetSum b fun k _ ↦ integrable_cutoff (w k)]
    exact Finset.sum_congr rfl fun k hk ↦ integral_cutoff (hb k hk)
  have comparison : ∀ t,
      (∑ k ∈ a, cutoff (w k) t) ≤ α * (∑ k ∈ s, cutoff (w k) t) + β * cutoff M t := by
    intro t
    by_cases ht : t ∈ Ioc (0 : ℝ) M
    · have hc : cutoff M t = 1 := Set.indicator_of_mem ht _
      rw [hc, mul_one, count_cutoff a w ht.1, count_cutoff s w ht.1]
      exact hcount t ht
    · have zero_at (b : Finset ι) (hb : ∀ k ∈ b, w k ≤ M) :
          (∑ k ∈ b, cutoff (w k) t) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        exact Set.indicator_of_notMem (fun hu ↦ ht ⟨hu.1, hu.2.trans (hb k hk)⟩) _
      rw [zero_at a (fun k hk ↦ (ha k hk).2), zero_at s (fun k hk ↦ (hs k hk).2)]
      simp [cutoff, Set.indicator_of_notMem ht]
  have result := integral_mono (sum_integrable a)
    (((sum_integrable s).const_mul α).add ((integrable_cutoff M).const_mul β)) comparison
  change (∫ t, ∑ k ∈ a, cutoff (w k) t) ≤
    (∫ t, α * (∑ k ∈ s, cutoff (w k) t) + β * cutoff M t) at result
  rw [integral_add ((sum_integrable s).const_mul α) ((integrable_cutoff M).const_mul β),
    integral_const_mul, integral_const_mul, sum_integral _ (fun k hk ↦ (ha k hk).1),
    sum_integral _ (fun k hk ↦ (hs k hk).1), integral_cutoff hM] at result
  exact result

/-- Interval counting bounds transfer to any nonnegative weight with
interval superlevel sets, including both weights in the triangular differencing sum. -/
theorem weighted_count_interval_le {lo hi : ℕ} (a : Finset ℕ) (w : ℕ → ℝ)
    (ha : a ⊆ Finset.Icc lo hi) {α β M : ℝ} (hβ : 0 ≤ β) (hM : 0 ≤ M)
    (hw : ∀ k ∈ Finset.Icc lo hi, 0 ≤ w k ∧ w k ≤ M)
    (hshape : ∀ {i j k : ℕ}, lo ≤ i → k ≤ hi → i ≤ j → j ≤ k → min (w i) (w k) ≤ w j)
    (hcount : ∀ i j, lo ≤ i → i ≤ j → j ≤ hi →
      ((a ∩ Finset.Icc i j).card : ℝ) ≤ α * ((Finset.Icc i j).card : ℝ) + β) :
    ∑ k ∈ a, w k ≤ α * (∑ k ∈ Finset.Icc lo hi, w k) + β * M := by
  classical
  apply weighted_count_le _ _ _ hM hw (fun k hk ↦ hw k (ha hk))
  intro t _
  let b := (Finset.Icc lo hi).filter (fun k ↦ t ≤ w k)
  change ((a.filter (fun k ↦ t ≤ w k)).card : ℝ) ≤ α * b.card + β
  by_cases hb : b.Nonempty
  · let i := b.min' hb
    let j := b.max' hb
    have hi' : i ∈ b := b.min'_mem hb
    have hj' : j ∈ b := b.max'_mem hb
    obtain ⟨hlo, hit⟩ := Finset.mem_filter.mp hi'
    obtain ⟨hhi, hjt⟩ := Finset.mem_filter.mp hj'
    have hij : i ≤ j := b.le_max' i hi'
    have interval : b = Finset.Icc i j := by
      ext k
      constructor
      · intro hk
        exact Finset.mem_Icc.mpr ⟨b.min'_le k hk, b.le_max' k hk⟩
      · intro hk
        obtain ⟨hik, hkj⟩ := Finset.mem_Icc.mp hk
        have hl := (Finset.mem_Icc.mp hlo).1
        have hh := (Finset.mem_Icc.mp hhi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl.trans hik, hkj.trans hh⟩,
          (le_min hit hjt).trans (hshape hl hh hik hkj)⟩
    have intersection : (a.filter (fun k ↦ t ≤ w k)) = a ∩ Finset.Icc i j := by
      rw [← interval]
      ext k
      constructor
      · intro hk
        obtain ⟨hk, hkt⟩ := Finset.mem_filter.mp hk
        exact Finset.mem_inter.mpr ⟨hk, Finset.mem_filter.mpr ⟨ha hk, hkt⟩⟩
      · intro hk
        obtain ⟨hk, hkb⟩ := Finset.mem_inter.mp hk
        exact Finset.mem_filter.mpr ⟨hk, (Finset.mem_filter.mp hkb).2⟩
    rw [interval, intersection]
    exact hcount i j (Finset.mem_Icc.mp hlo).1 hij (Finset.mem_Icc.mp hhi).2
  · have hb' := Finset.not_nonempty_iff_eq_empty.mp hb
    have hempty : a.filter (fun k ↦ t ≤ w k) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro k hk
      have : k ∈ b := Finset.mem_filter.mpr ⟨ha (Finset.mem_filter.mp hk).1,
        (Finset.mem_filter.mp hk).2⟩
      simp [hb'] at this
    simpa [hb', hempty] using hβ

end OppermannP2.BrunLag
