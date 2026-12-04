import OppermannP2.Analytic.AdaptiveD9BandFixedPhysical
import Mathlib.Data.Rat.BigOperators

/-! The cleared lower refund from a fixed set of physical boxes grows affinely. -/

namespace OppermannP2.AdaptiveD9BandRefundAffine

open Finset
open AdaptiveD9BandFixedPhysical (growth initialGap)

def slopeQ (boxes : Finset (ℕ × ℕ)) (J Y : ℕ) (paid : (ℕ × ℕ) → ℕ) : ℚ :=
  ∑ b ∈ boxes, (4 : ℚ) * (Y * paid b : ℕ) / (initialGap J Y b : ℕ)

theorem sum_growth_eq (boxes : Finset (ℕ × ℕ)) (paid : (ℕ × ℕ) → ℕ)
    (J₀ Y₀ J Y : ℕ) :
    (∑ b ∈ boxes, growth J₀ Y₀ J Y b * ((Y₀ : ℝ) * paid b)) =
      (Y₀ * ∑ b ∈ boxes, paid b : ℕ) +
        (((J - Y) - (J₀ - Y₀) : ℕ) : ℝ) * (slopeQ boxes J₀ Y₀ paid : ℝ) := by
  simp only [slopeQ, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat,
    Rat.cast_natCast, Nat.cast_mul, Nat.cast_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  unfold growth
  push_cast
  ring

theorem lower_of_slope (boxes : Finset (ℕ × ℕ)) (paid : (ℕ × ℕ) → ℕ)
    (J₀ Y₀ J Y slope : ℕ) (bound : (slope : ℚ) ≤ slopeQ boxes J₀ Y₀ paid) :
    (Y₀ * ∑ b ∈ boxes, paid b : ℕ) + (((J - Y) - (J₀ - Y₀)) * slope : ℕ) -
        ((boxes.card : ℝ) * 256) * Y ≤
      (∑ b ∈ boxes, growth J₀ Y₀ J Y b * ((Y₀ : ℝ) * paid b)) -
        ((boxes.card : ℝ) * 256) * Y := by
  simp only [sum_growth_eq, Nat.cast_mul]
  have castBound : (slope : ℝ) ≤ (slopeQ boxes J₀ Y₀ paid : ℝ) := by exact_mod_cast bound
  exact sub_le_sub_right (add_le_add_right (mul_le_mul_of_nonneg_left castBound (by positivity)) _) _

#print axioms sum_growth_eq
#print axioms lower_of_slope

end OppermannP2.AdaptiveD9BandRefundAffine
