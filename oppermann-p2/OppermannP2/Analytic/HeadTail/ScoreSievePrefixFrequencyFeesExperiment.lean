import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

namespace OppermannP2.ScoreSievePrefixFrequencyFeesExperiment

open Real
noncomputable section

def tail (s : ℝ) : ℝ := (128/π^2)/(1-(2:ℝ)^(s-2))
def high (s : ℝ) : ℝ := (2:ℝ)*5^s + tail s * 5^(s-2)

private theorem power_upper {x s u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (h : x^(s*4) ≤ u^4) : x^s ≤ u := by
  by_contra! above
  have big := pow_lt_pow_left₀ above hu (by decide : (4:ℕ) ≠ 0)
  have same : (x^s)^4 = x^(s*4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  rw [same] at big
  exact (not_lt_of_ge h) big

private theorem piTerm : (128:ℝ)/π^2 ≤ 128/(3.14159:ℝ)^2 := by
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  apply pow_le_pow_left₀ (by norm_num)
  linarith only [pi_gt_d6]

private theorem tail_le {s u : ℝ} (uHi : u < 1) (rpowHi : (2:ℝ)^(s-2) ≤ u) :
    tail s ≤ (128/(3.14159:ℝ)^2)/(1-u) := by
  unfold tail
  have p : 0 < 1-u := by linarith
  calc
    _ ≤ (128/(3.14159:ℝ)^2)/(1-(2:ℝ)^(s-2)) :=
      div_le_div_of_nonneg_right piTerm (by linarith)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) p (by linarith)

private theorem fifthHalf : (5:ℝ)^(1/2:ℝ) ≤ 2.236068 := by
  apply power_upper (by norm_num) (by norm_num)
  rw [show ((1/2:ℝ)*4) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  norm_num

private theorem fifthFiveQuarters : (5:ℝ)^(5/4:ℝ) ≤ 7.476744 := by
  apply power_upper (by norm_num) (by norm_num)
  rw [show ((5/4:ℝ)*4) = ((5:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  norm_num

private theorem invTwoThreeHalves : (2:ℝ)^((1/2:ℝ)-2) ≤ 0.353553391 := by
  apply power_upper (by norm_num) (by norm_num)
  rw [show (((1/2:ℝ)-2)*4) = -((6:ℕ):ℝ) by norm_num,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
  norm_num

private theorem invFiveThreeHalves : (5:ℝ)^((1/2:ℝ)-2) ≤ 0.089442720 := by
  apply power_upper (by norm_num) (by norm_num)
  rw [show (((1/2:ℝ)-2)*4) = -((6:ℕ):ℝ) by norm_num,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 5), Real.rpow_natCast]
  norm_num

private theorem invTwoThreeQuarters : (2:ℝ)^((5/4:ℝ)-2) ≤ 0.594603558 := by
  apply power_upper (by norm_num) (by norm_num)
  rw [show (((5/4:ℝ)-2)*4) = -((3:ℕ):ℝ) by norm_num,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
  norm_num

private theorem invFiveThreeQuarters : (5:ℝ)^((5/4:ℝ)-2) ≤ 0.299069757 := by
  apply power_upper (by norm_num) (by norm_num)
  rw [show (((5/4:ℝ)-2)*4) = -((3:ℕ):ℝ) by norm_num,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 5), Real.rpow_natCast]
  norm_num

private theorem tail_half : tail (1/2) ≤ (128/(3.14159:ℝ)^2)/(1-0.353553391) :=
  tail_le (by norm_num) invTwoThreeHalves

private theorem tail_one :
    tail 1 ≤ (128/(3.14159:ℝ)^2)/(1-1/2) := by
  apply tail_le (by norm_num)
  rw [show (1:ℝ)-2 = -(1:ℝ) by norm_num,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_one]
  norm_num

private theorem tail_fiveQuarters :
    tail (5/4) ≤ (128/(3.14159:ℝ)^2)/(1-0.594603558) :=
  tail_le (by norm_num) invTwoThreeQuarters

theorem low_half : (128/π^2)/(1-(2:ℝ)^((1/2:ℝ)-2)) ≤ 20.1 :=
  tail_half.trans (by norm_num)

theorem low_one : (128/π^2)/(1-(2:ℝ)^((1:ℝ)-2)) ≤ 26 :=
  tail_one.trans (by norm_num)

theorem low_fiveQuarters : (128/π^2)/(1-(2:ℝ)^((5/4:ℝ)-2)) ≤ 34 :=
  tail_fiveQuarters.trans (by norm_num)

theorem high_half : 2*(5:ℝ)^(1/2:ℝ)+(128/π^2)*5^((1/2:ℝ)-2)/(1-(2:ℝ)^((1/2:ℝ)-2)) ≤ 6.27 := by
  rw [mul_div_right_comm]
  change high (1/2) ≤ 6.27
  exact (add_le_add (mul_le_mul_of_nonneg_left fifthHalf (by norm_num))
    (mul_le_mul tail_half invFiveThreeHalves (by positivity) (by norm_num))).trans (by norm_num)

theorem high_one : 2*(5:ℝ)^(1:ℝ)+(128/π^2)*5^((1:ℝ)-2)/(1-(2:ℝ)^((1:ℝ)-2)) ≤ 15.2 := by
  rw [mul_div_right_comm]
  change high 1 ≤ 15.2
  have eq : (5:ℝ)^((1:ℝ)-2) = 1/5 := by
    rw [show (1:ℝ)-2 = -(1:ℝ) by norm_num,
        Real.rpow_neg (by norm_num : (0:ℝ) ≤ 5), Real.rpow_one]
    norm_num
  unfold high
  rw [eq,Real.rpow_one]
  calc
    _ ≤ 2*5 + ((128/(3.14159:ℝ)^2)/(1-1/2))*(1/5) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right tail_one (by norm_num))
    _ ≤ _ := by norm_num

theorem high_fiveQuarters : 2*(5:ℝ)^(5/4:ℝ)+(128/π^2)*5^((5/4:ℝ)-2)/(1-(2:ℝ)^((5/4:ℝ)-2)) ≤ 24.6 := by
  rw [mul_div_right_comm]
  change high (5/4) ≤ 24.6
  exact (add_le_add (mul_le_mul_of_nonneg_left fifthFiveQuarters (by norm_num))
    (mul_le_mul tail_fiveQuarters invFiveThreeQuarters (by positivity) (by norm_num))).trans (by norm_num)

#print axioms high_half
#print axioms high_one
#print axioms high_fiveQuarters
#print axioms low_half
#print axioms low_one
#print axioms low_fiveQuarters

end
end OppermannP2.ScoreSievePrefixFrequencyFeesExperiment
