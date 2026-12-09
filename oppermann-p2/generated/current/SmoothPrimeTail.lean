import LogWeightedPrimeInterval
import LogWeightedPrimeSmall
import SmoothReciprocalEnergy
import OppermannP2.Analytic.CompactThetaVerified

/-! A uniform prime tail bound for the smooth reciprocal second moment. -/

namespace OppermannP2.SmoothPrimeTail

open Finset Real
open scoped Classical

noncomputable section

theorem interval_mass_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (P : Finset ℕ)
    (support : ∀ p ∈ P, p.Prime ∧ Odd p ∧ a ≤ (p : ℝ) ∧ (p : ℝ) ≤ b) :
    (∑ p ∈ P, log (p : ℝ) / p) ≤ log b - log a + 0.37 := by
  by_cases below : b ≤ 1024
  · exact LogWeightedPrimeSmall.mass_le P ha hab below support
  have theta := CompactThetaCount.theta4
  by_cases above : 1024 ≤ a
  · have bound := LogWeightedPrimeInterval.mass_le_from_1024 above hab theta
      (fun p hp => ⟨(support p hp).1, (support p hp).2.2⟩)
    linarith only [bound]
  let small := P.filter (fun p : ℕ => (p : ℝ) < 1024)
  let large := P.filter (fun p : ℕ => ¬ (p : ℝ) < 1024)
  have smallBound := LogWeightedPrimeSmall.mass_le_1024 small ha (le_of_not_ge above) (by
    intro p hp
    obtain ⟨mem, edge⟩ := mem_filter.mp hp
    obtain ⟨prime, odd, low, _⟩ := support p mem
    exact ⟨prime, odd, low, edge.le⟩)
  have largeBound := LogWeightedPrimeInterval.mass_le_from_1024 (P := large) le_rfl
    (le_of_not_ge below) theta (by
      intro p hp
      obtain ⟨mem, edge⟩ := mem_filter.mp hp
      exact ⟨(support p mem).1, le_of_not_gt edge, (support p mem).2.2.2⟩)
  rw [← sum_filter_add_sum_filter_not P (fun p : ℕ => (p : ℝ) < 1024)
    (fun p : ℕ => log (p : ℝ) / p)]
  change (∑ p ∈ small, log (p : ℝ) / p) + (∑ p ∈ large, log (p : ℝ) / p) ≤ _
  linarith only [smallBound, largeBound]

theorem prime_tail_bound {T : ℝ} (T_gt_one : 1 < T) (P : Finset ℕ)
    (support : ∀ p ∈ P, p.Prime ∧ Odd p ∧ (p : ℝ) ≤ T) :
    SmoothReciprocalEnergy.PrimeTailBound P T (0.37 / log T) := by
  intro u hu
  have log_pos_T := log_pos T_gt_one
  let a := exp (u * log T)
  have ha : 1 ≤ a := one_le_exp_iff.mpr (mul_nonneg hu.1 log_pos_T.le)
  have haT : a ≤ T := (le_log_iff_exp_le (lt_trans zero_lt_one T_gt_one)).mp
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hu.2 log_pos_T.le)
  have raw := interval_mass_le ha haT (P.filter (fun p : ℕ => u ≤ log p / log T))
    (by
      intro p hp
      obtain ⟨mem, score⟩ := mem_filter.mp hp
      obtain ⟨prime, odd, upper⟩ := support p mem
      have pp : 0 < (p : ℝ) := by exact_mod_cast prime.pos
      exact ⟨prime, odd, (le_log_iff_exp_le pp).mp ((le_div_iff₀ log_pos_T).mp score), upper⟩)
  rw [show log a = u * log T from log_exp _] at raw
  have sumDiv :
      (∑ p ∈ P.filter (fun p : ℕ => u ≤ log p / log T), SmoothReciprocalEnergy.primeMass T p) =
        (∑ p ∈ P.filter (fun p : ℕ => u ≤ log p / log T), log p / p) / log T := by
    rw [Finset.sum_div]
    exact sum_congr rfl (fun p _ => by rw [SmoothReciprocalEnergy.primeMass, div_div])
  rw [sumDiv]
  calc
    _ ≤ (log T - u * log T + 0.37) / log T :=
      div_le_div_of_nonneg_right raw log_pos_T.le
    _ = 1 - u + 0.37 / log T := by field_simp [log_pos_T.ne']

#print axioms interval_mass_le
#print axioms prime_tail_bound

end
end OppermannP2.SmoothPrimeTail
