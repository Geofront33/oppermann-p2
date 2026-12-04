module

public import LegendreP2.NestedCountConclusion

@[expose] public section

namespace LegendreP2.NestedAssembly
open NestedConclusion

/-- With the certified size of the two actual presieve supports and the
shorter coordinate split, all normalized floor errors cost less than the
tenth part of the manuscript's allowance. -/
theorem physical_error_sharp {C : ℝ} (hd : Cutpoints.Dusart56 C) {n : ℕ}
    (hn : 2≤n) (hl : 8900≤L n) : |combine n (error n)| < 0.000115 * volume n := by
  have b := mul_le_mul_of_nonneg_right (presieve_count n)
    (by norm_num : (0:ℝ)≤10*3*13*(0.19/0.27)^5)
  have h := scaled_error_normalized hd hn hl (k:=10) (by norm_num) (by nlinarith only [b,Real.exp_pos 65.2])
  linarith only [h]

/-- A direct usable square criterion when the linear sieve constants change. -/
theorem inSquare_of_sharp_main {C : ℝ} (hd : Cutpoints.Dusart56 C) {n : ℕ} (hn : 2≤n)
    (hl : 8900≤L n) (mainLower : 0.000116*volume n ≤ combine n (main n)) : InSquare n := by
  have lower := actual_ge_of_main_and_error hn hl mainLower (abs_lt.mp (physical_error_sharp hd hn hl)).1.le
  exact inSquare_of_actual hd hn hl ((by norm_num : (0.000001:ℝ) ≤ 0.000116-0.000115).trans lower)

end LegendreP2.NestedAssembly
