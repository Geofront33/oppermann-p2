import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Sum logarithms in a narrow bucket using its count and first moment. -/

namespace OppermannP2.ButheTransfer

open Real

/-- In a multiplicative interval `[a, a(1+r)]`, the count and first moment of a
finite set suffice for enclosing the sum of logarithms. The residual interval
has width at most `count * r²`. -/
theorem logBucket_bounds {ι : Type*} (sites : Finset ι) {f : ι → ℝ} {a r : ℝ}
    (a0 : 0 < a) (r0 : 0 ≤ r) (range : ∀ i ∈ sites, a ≤ f i ∧ f i ≤ a * (1 + r)) :
    let count : ℝ := sites.card
    let delta := (∑ i ∈ sites, f i) - count * a
    let low := count * log a + delta / (a * (1 + r))
    let high := count * log a + delta / a
    low ≤ (∑ i ∈ sites, log (f i)) ∧ (∑ i ∈ sites, log (f i)) ≤ high ∧
      high - low ≤ count * r ^ 2 := by
  let C : ℝ := sites.card
  let D := (∑ i ∈ sites, f i) - C * a
  have aR : 0 < a * (1 + r) := mul_pos a0 (by linarith only [r0])
  have difference : (∑ i ∈ sites, (f i - a)) = D := by
    rw [Finset.sum_sub_distrib]
    simp [D, C, nsmul_eq_mul]
  have point (i : ι) (hi : i ∈ sites) :
      log a + (f i - a) / (a * (1 + r)) ≤ log (f i) ∧
        log (f i) ≤ log a + (f i - a) / a := by
    obtain ⟨ile, ihi⟩ := range i hi
    have ip := a0.trans_le ile
    have low := one_sub_inv_le_log_of_pos (div_pos ip a0)
    have high := log_le_sub_one_of_pos (div_pos ip a0)
    rw [log_div ip.ne' a0.ne', inv_div] at low
    rw [log_div ip.ne' a0.ne'] at high
    have lowRatio : (f i - a) / f i = 1 - a / f i := by rw [sub_div, div_self ip.ne']
    have highRatio : (f i - a) / a = f i / a - 1 := by rw [sub_div, div_self a0.ne']
    rw [← lowRatio] at low
    rw [← highRatio] at high
    have compare := div_le_div_of_nonneg_left (sub_nonneg.mpr ile) ip ihi
    exact ⟨by linarith only [compare, low], by linarith only [high]⟩
  have sumLeft := Finset.sum_le_sum fun i hi => (point i hi).1
  have sumRight := Finset.sum_le_sum fun i hi => (point i hi).2
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div, difference]
    at sumLeft sumRight
  refine ⟨sumLeft, sumRight, ?_⟩
  change C * log a + D / a - (C * log a + D / (a * (1 + r))) ≤ C * r ^ 2
  have delta : D ≤ C * (a * r) := by
    rw [← difference]
    calc
      _ ≤ ∑ _ ∈ sites, a * r := by
        apply Finset.sum_le_sum
        intro i hi
        have e := (range i hi).2
        linarith only [e]
      _ = _ := by simp [C, nsmul_eq_mul]
  have deltaDiv : D / a ≤ C * r := by
    apply (div_le_iff₀ a0).mpr
    convert delta using 1
    ring
  have ratio : r / (1 + r) ≤ r := div_le_self r0 (by linarith only [r0])
  have rp : 0 < 1 + r := by linarith only [r0]
  calc
    _ = (D / a) * (r / (1 + r)) := by field_simp; ring
    _ ≤ (C * r) * r :=
      mul_le_mul deltaDiv ratio (div_nonneg r0 rp.le) (mul_nonneg (by positivity) r0)
    _ = _ := by ring

end OppermannP2.ButheTransfer
