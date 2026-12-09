import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A harmonic upper bound on arbitrary subsets of odd integers in a real interval. -/

namespace OppermannP2.SmoothOddHarmonic

open Finset Real

/-- Each odd integer after its predecessor is paid by the logarithmic gap. -/
private theorem reciprocal_le_log_gap {m n : ℕ} (hm : Odd m) (hn : Odd n) (lt : m < n) :
    (1 : ℝ) / n ≤ (log (n : ℝ) - log (m : ℝ)) / 2 := by
  have step : m + 2 ≤ n := by
    obtain ⟨i, hi⟩ := hm
    obtain ⟨j, hj⟩ := hn
    omega
  have m_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm.pos
  have n_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn.pos
  have step_real : (m : ℝ) + 2 ≤ n := by exact_mod_cast step
  have cmp := log_le_sub_one_of_pos (div_pos m_pos n_pos)
  rw [log_div m_pos.ne' n_pos.ne'] at cmp
  have ratio : (m : ℝ) / n - 1 ≤ -(2 / (n : ℝ)) := by
    calc
      _ = ((m : ℝ) - n) / n := by rw [sub_div, div_self n_pos.ne']
      _ ≤ _ := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right (by linarith only [step_real]) n_pos.le
  have h := cmp.trans ratio
  simp only [div_eq_mul_inv, one_mul] at h ⊢
  linarith only [h]

/-- The first occupied point costs at most the lesser of one and the reciprocal
of the lower endpoint. All later points are paid by telescoping log gaps. -/
theorem reciprocal_sum_le_min (S : Finset ℕ) {a b : ℝ} (a_pos : 0 < a) (ab : a ≤ b)
    (support : ∀ n ∈ S, a ≤ (n : ℝ) ∧ (n : ℝ) ≤ b ∧ Odd n) :
    (∑ n ∈ S, (1 : ℝ) / n) ≤ min 1 (1 / a) + (log b - log a) / 2 := by
  refine (Finset.induction_on_max (motive := fun T : Finset ℕ => ∀ B : ℝ, a ≤ B →
      (∀ n ∈ T, a ≤ (n : ℝ) ∧ (n : ℝ) ≤ B ∧ Odd n) →
      (∑ n ∈ T, (1 : ℝ) / n) ≤ min 1 (1 / a) + (log B - log a) / 2)
      S ?_ ?_) b ab support
  · intro B aB _
    rw [sum_empty]
    exact add_nonneg (le_min zero_le_one (by positivity))
      (div_nonneg (sub_nonneg.mpr (log_le_log a_pos aB)) (by norm_num))
  · intro n T before ih B aB support'
    obtain ⟨an, nB, n_odd⟩ := support' n (mem_insert_self n T)
    have outside : n ∉ T := fun hn => (lt_irrefl n) (before n hn)
    have B_log := log_le_log (a_pos.trans_le an) nB
    rw [sum_insert outside]
    by_cases occupied : T.Nonempty
    · let m := T.max' occupied
      have m_mem : m ∈ T := max'_mem T occupied
      obtain ⟨am, _, m_odd⟩ := support' m (mem_insert_of_mem m_mem)
      have past := ih (m : ℝ) am (fun k hk =>
        ⟨(support' k (mem_insert_of_mem hk)).1,
          Nat.cast_le.mpr (le_max' T k hk), (support' k (mem_insert_of_mem hk)).2.2⟩)
      have gap := reciprocal_le_log_gap m_odd n_odd (before m m_mem)
      linarith only [past, gap, B_log]
    · rw [not_nonempty_iff_eq_empty.mp occupied, sum_empty, add_zero]
      have n_pos := a_pos.trans_le an
      have first : (1 : ℝ) / n ≤ min 1 (1 / a) := by
        refine le_min ?_ (div_le_div_of_nonneg_left zero_le_one a_pos an)
        apply (div_le_iff₀ n_pos).mpr
        simpa using (show (1 : ℝ) ≤ n by exact_mod_cast n_odd.pos)
      have B_log := log_le_log a_pos aB
      linarith only [first, B_log]

/-- Uniform bound for a finite subset of odd positive integers in `[a,b]`. -/
theorem reciprocal_sum_le (S : Finset ℕ) {a b : ℝ} (a_pos : 0 < a) (ab : a ≤ b)
    (support : ∀ n ∈ S, a ≤ (n : ℝ) ∧ (n : ℝ) ≤ b ∧ Odd n) :
    (∑ n ∈ S, (1 : ℝ) / n) ≤ 1 + (log b - log a) / 2 := by
  apply (reciprocal_sum_le_min S a_pos ab support).trans
  linarith only [min_le_left (1 : ℝ) (1 / a)]

end OppermannP2.SmoothOddHarmonic
