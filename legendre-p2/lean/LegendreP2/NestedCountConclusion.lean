module

public import LegendreP2.NestedCountBridge
public import LegendreP2.NestedSupportCount

@[expose] public section

namespace LegendreP2.NestedAssembly
open NestedConclusion NestedSupportCount
noncomputable section

attribute [local irreducible] choices

theorem presieve_count (n : ℕ) : ((smallSupport n true).card:ℝ)+(smallSupport n false).card ≤ Real.exp 65.2 := by
  have h := add_le_add (actual_count n false) (actual_count n true)
  have pos : 0 < choices 87 false 0 + choices 87 true 0 := by rw [counts.1,counts.2]; decide
  have e := Real.exp_lt_exp.mpr log_bound
  rw [Real.exp_log (by exact_mod_cast pos)] at e
  push_cast at e
  rw [add_comm]
  apply le_trans _ e.le
  exact_mod_cast h

/-- The physical remainder bound for the actual signed nested weighted sieve. -/
theorem physical_error {C : ℝ} (hd : Cutpoints.Dusart56 C) {n : ℕ} (hn : 2≤n) (hl : 8900≤L n) :
    |combine n (error n)| < 0.00115*volume n :=
  combined_error_normalized hd hn hl ((presieve_count n).trans (Real.exp_le_exp.mpr (by norm_num)))

/-- Once the ordinary and small sieve model lower bound holds, the explicit
square-interval conclusion follows, including the certified finite support. -/
theorem inSquare_of_main {C : ℝ} (hd : Cutpoints.Dusart56 C) {n : ℕ} (hn : 2≤n) (hl : 8900≤L n)
    (lower : model n*volume n ≤ combine n (main n)) : InSquare n :=
  inSquare_of_main_and_error hd hn hl lower (abs_lt.mp (physical_error hd hn hl)).1.le

end
end LegendreP2.NestedAssembly
