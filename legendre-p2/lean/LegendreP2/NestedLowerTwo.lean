module

public import LegendreP2.NestedNormalization
public import LegendreP2.NestedLayerSeries

@[expose] public section

namespace LegendreP2.NestedLayers
open Real MeasureTheory Set Filter Topology
noncomputable section

/-- The corrected even parity sum reaches 1 exactly at the sieve's lower
endpoint. This is an identity about the actual recursively defined fₙ. -/
theorem lower_two : lower 2=0 := by
  have c₁ : ContinuousOn upper (Ici 2) := by
    apply continuousOn_const.add
    apply (series_cont (m:=1) (by decide)).mono
    norm_num [start,Nat.odd_iff]
  have c₂ : ContinuousOn lower (Ici 2) := by
    apply continuousOn_const.sub
    simpa [start,Nat.odd_iff] using (series_cont (m:=2) (by decide))
  have cg:=continuousOn_id.mul (c₁.sub c₂)
  let g (s:ℝ):=s*(upper s-lower s)
  let C : ℝ:=12*exp 2*(1-0.9607)⁻¹
  have hc : 0≤C := by dsimp [C]; positivity
  have b (s:ℝ) (h:3≤s) : ‖g s‖≤C*exp (-s) := difference_decay h
  have integrable : IntegrableOn g (Ioi 2) := by
    have left : IntegrableOn g (Ioc 2 3) := (cg.mono (show Icc 2 3⊆Ici (2:ℝ) from fun _ hx=>hx.1)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have right : IntegrableOn g (Ioi 3) := by
      apply ((integrableOn_exp_neg_Ioi 3).const_mul C).mono' ((cg.mono (show Ioi 3⊆Ici (2:ℝ) from fun x hx=>show (2:ℝ)≤x from (show (2:ℝ)≤3 by norm_num).trans hx.le)).aestronglyMeasurable measurableSet_Ioi)
      filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (3:ℝ)))] with x hx using b x hx.le
    rw [←Ioc_union_Ioi_eq_Ioi (by norm_num : (2:ℝ)≤3)]
    exact left.union right
  have vanish : Tendsto (fun s=>(s-1)*g s) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (g:=fun s:ℝ=>(s*exp (-s))*C)
    · exact Eventually.of_forall (fun _=>norm_nonneg _)
    · filter_upwards [eventually_ge_atTop (3:ℝ)] with x hx
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤x-1)]
      exact (mul_le_mul (show x-1≤x by linarith) (b x hx) (norm_nonneg _) (by linarith)).trans_eq (by ring)
    · simpa using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).mul_const C
  exact NestedNormalization.lower_two_of_delay (fun _=>upper_plateau) (continuousOn_id.mul c₁)
    (continuousOn_id.mul c₂) (fun _=>upper_deriv) (fun _=>lower_deriv) integrable vanish

end
end LegendreP2.NestedLayers
