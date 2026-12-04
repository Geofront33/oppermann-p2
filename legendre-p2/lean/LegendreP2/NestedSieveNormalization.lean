module

public import LegendreP2.NestedActualBuchstab
public import LegendreP2.NestedBuchstabLaplace

@[expose] public section

namespace LegendreP2.NestedLayers
open Set Real NestedAssembly NestedBJS NestedBuchstabLaplace
noncomputable section

theorem buchstabData : Data omega ((upper 1+1)/initialMass) :=
  ⟨omega_measurable, omega_bound, omega_equation⟩

/-- The initial upper mass of the convergent layer sum is exactly 2 exp(γ). -/
theorem initialMass_eq : initialMass = c₀ := by
  have e := limit_normalization buchstabData omega_integrable_error
  rw [exp_neg] at e
  have v := (div_eq_iff initialMass_pos.ne').mp e
  unfold c₀
  calc
    initialMass = (exp eulerMascheroniConstant) *
        ((exp eulerMascheroniConstant)⁻¹*initialMass) := by
      rw [←mul_assoc,mul_inv_cancel₀ (exp_pos _).ne',one_mul]
    _ = _ := by rw [←v]; ring

/-- The same explicit pair of actual sieve functions verifies both the
standard delay system (8) and the parity-corrected layer series (13)–(14). -/
theorem normalized_sieve :
    SieveFunctions ordinaryUpper ordinaryLower ∧ LayerFunctions ordinaryUpper ordinaryLower fn :=
  ⟨sieveFunctions_of_mass lower_two initialMass_eq, ordinaryLayerFunctions⟩

end
end LegendreP2.NestedLayers
