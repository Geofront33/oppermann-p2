module

public import LegendreP2.DirectGrid
public import LegendreP2.NestedActualComponents
public import LegendreP2.NestedSieveNormalization
public import LegendreP2.NestedDirectBJS
public import LegendreP2.NestedCountConclusion

@[expose] public section

namespace LegendreP2
open NestedConclusion NestedAssembly
noncomputable section

/-- The continuous layers, their numerical bounds, their parity expansions
and the two ordinary Rosser weight inequalities are discharged internally. -/
theorem square_main_from_dusart {C : ℝ} (hd : Cutpoints.Dusart56 C)
    {n : ℕ} (hn : 2 ≤ n) (hl : 8900 ≤ L n) :
    0.002196*volume n ≤ combine n (main n) := by
  have actual := NestedLayers.componentBounds (C:=NestedDirectTau.coefficient) (by
    intro k hk
    have b := DirectGrid.uniform hk
    simpa only [NestedDirectTau.coefficient,show k-1+1=k by omega] using b)
  exact NestedDirectTau.main_margin hd NestedLayers.normalized_sieve.1
    NestedLayers.normalized_sieve.2 actual hn hl

theorem inSquare_of_dusart {C : ℝ} (hd : Cutpoints.Dusart56 C)
    {n : ℕ} (hn : 2 ≤ n) (hl : 8900 ≤ L n) : InSquare n := by
  have lower := actual_ge_of_main_and_error hn hl (square_main_from_dusart hd hn hl)
    (abs_lt.mp (physical_error hd hn hl)).1.le
  exact inSquare_of_actual hd hn hl ((by norm_num : (0.000001:ℝ) ≤ 0.002196-0.00115).trans lower)

end
end LegendreP2
