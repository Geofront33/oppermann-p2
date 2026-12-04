module

public import LegendreP2.NestedDirectTau
public import LegendreP2.NestedLayerInduction

@[expose] public section

namespace LegendreP2.NestedDirectTau
open NestedBJS NestedFirstFailure NestedAssembly NestedConclusion
noncomputable section

theorem error_recurrence : ErrorRecurrence coefficient value :=
  errorRecurrence_of_step le_rfl (fun j => Rat.cast_nonneg.mpr (DirectGrid.coeff_nonneg (j+1)))
    value_positive value_succ

theorem raw {F f fn} (models : LayerFunctions F f fn) (components : ComponentBounds fn coefficient) :
    RawBJS F f (∑' j,value (2*j)) (∑' j,value (2*j+1)) :=
  raw_of_components models components error_recurrence summable_values.1.hasSum summable_values.2.hasSum

theorem main_margin {C : ℝ} (hd : Cutpoints.Dusart56 C) {F f fn}
    (sys : SieveFunctions F f) (models : LayerFunctions F f fn) (components : ComponentBounds fn coefficient)
    {n : ℕ} (hn : 2≤n) (hL : 8900≤L n) : 0.002196*volume n≤combine n (main n) :=
  repaired_main_of_bjs hd sys (raw models components) (sum_bounds.1.trans (by norm_num))
    (sum_bounds.2.trans (by norm_num)) hn hL

end
end LegendreP2.NestedDirectTau
