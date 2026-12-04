module

public import LegendreP2.NestedBJSPublished

@[expose] public section

namespace LegendreP2.NestedBJS
open NestedFirstFailure NestedAssembly NestedConclusion
noncomputable section

/-- The two strictly signed BJS estimates on the actual mass, with the
raw linear-sieve functions and their two real coefficients. -/
structure RawBJS (F f : ℝ→ℝ) (co ce : ℝ) : Prop where
  upper : ∀ {ps z D}, Domain ps z D → let s:=Real.log D/Real.log z
    mass D ps true < density t ps*(F s+0.00012*co*(Real.exp 2*h7 s))
  lower : ∀ {ps z D}, Domain ps z D → let s:=Real.log D/Real.log z
    2≤s → density t ps*(f s-0.00012*ce*(Real.exp 2*h7 s)) < mass D ps false

private theorem domain_values {ps z D} (dom : Domain ps z D) : 0<density t ps ∧ 1≤Real.log D/Real.log z := by
  constructor
  · apply List.prod_pos; intro x h; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (dom.elements p hp).1.one_lt))
  · have zz := dom.z_ge_two
    exact (one_le_div (Real.log_pos (by linarith))).mpr (Real.log_le_log (by linarith) dom.z_le_level)

/-- Only the numerical bounds on the two coefficients are used to replace
those coefficients by explicit values. The mass estimates remain separate. -/
theorem repaired_mass_bounds {F f : ℝ→ℝ} {co ce : ℝ} (sys : SieveFunctions F f)
    (raw : RawBJS F f co ce) (hco : co≤136) (hce : ce≤140) : UpperMassBound 136 ∧ LowerMassBound 140 := by
  constructor
  · intro ps z D dom
    obtain ⟨den,hs⟩ := domain_values dom
    have h := raw.upper dom
    dsimp only at h ⊢
    rw [damping_eq_h7 hs,mul_comm (density t ps)] at h
    have d : 0≤damping (Real.log D/Real.log z) := by unfold damping; positivity
    have hmul := mul_le_mul_of_nonneg_right hco d
    linarith only [(div_lt_iff₀ den).mpr h,upper_envelope sys hs,hmul]
  · intro ps z D dom
    dsimp only
    intro hs₂
    obtain ⟨den,hs⟩ := domain_values dom
    have h := raw.lower dom hs₂
    rw [damping_eq_h7 hs,mul_comm (density t ps)] at h
    have d : 0≤damping (Real.log D/Real.log z) := by unfold damping; positivity
    have hmul := mul_le_mul_of_nonneg_right hce d
    linarith only [(lt_div_iff₀ den).mpr h,lower_envelope sys hs₂,hmul]

/-- Transport of the explicit, unnormalized BJS inequalities to the real
square-window main term. The numerical bounds on the coefficient series
enter as separate hypotheses. -/
theorem repaired_main_of_bjs {C co ce : ℝ} (hd : Cutpoints.Dusart56 C) {F f : ℝ→ℝ}
    (sys : SieveFunctions F f) (raw : RawBJS F f co ce) (hco : co≤136) (hce : ce≤140)
    {n : ℕ} (hn : 2≤n) (hl : 8900≤L n) : 0.002196*volume n ≤ combine n (main n) := by
  obtain ⟨up,low⟩ := repaired_mass_bounds sys raw hco hce
  obtain ⟨lo,hi⟩ := base_bounds_with hd (by norm_num : (0:ℝ)≤136) up low hn hl
  exact repaired_main hd hl (by norm_num) (by norm_num) (by norm_num) lo hi
    (fun _ hp => marked_bounds_with hd (by norm_num) up hn hl hp)

end
end LegendreP2.NestedBJS
