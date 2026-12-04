module

public import LegendreP2.NestedExponentialIntegral

@[expose] public section

namespace LegendreP2.Buchstab
open Filter Real Set MeasureTheory Topology
noncomputable section

private theorem kernel_integral {t : ℝ} (ht : 0<t) :
    (∫ s in Ioi (1:ℝ), exp (-(t*s))) = t⁻¹*exp (-t) := by
  simpa only [one_mul,mul_one,integral_exp_neg_Ioi,smul_eq_mul] using
    (integral_comp_mul_left_Ioi (fun x:ℝ => exp (-x)) 1 ht)

private theorem kernel_summable {t : ℝ} (ht : 0<t) :
    IntegrableOn (fun s : ℝ => exp (-(t*s))) (Ioi 1) := by
  by_contra no
  have v := kernel_integral ht
  rw [integral_undef no] at v
  exact (mul_pos (inv_pos.mpr ht) (exp_pos _)).ne v

/-- Abelian limit when the difference from the limiting value is integrable. -/
theorem abelian {ω : ℝ→ℝ} {l : ℝ} (h : IntegrableOn (fun s => ω s-l) (Ioi 1)) :
    Tendsto (fun t : ℝ => t*(∫ s in Ioi (1:ℝ), exp (-(t*s))*ω s)) (𝓝[>] 0) (𝓝 l) := by
  let W := fun t : ℝ => ∫ s in Ioi (1:ℝ), exp (-(t*s))*ω s
  let D := ∫ s in Ioi (1:ℝ), ‖ω s-l‖
  have dist (t : ℝ) (ht : 0<t) : ‖t*W t-exp (-t)*l‖≤t*D := by
    let g := fun s : ℝ=>exp (-(t*s))*(ω s-l)
    have mass (s : ℝ) (hs : s∈Ioi (1:ℝ)) : ‖g s‖≤‖ω s-l‖ := by
      rw [show g s=exp (-(t*s))*(ω s-l) by rfl,norm_mul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      apply mul_le_of_le_one_left (norm_nonneg _)
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.le (by linarith [hs.out])))
    have gi : IntegrableOn g (Ioi 1) := by
      apply h.norm.mono' (AEStronglyMeasurable.mul (by fun_prop) h.aestronglyMeasurable)
      filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (1:ℝ)))] with s hs using mass s hs
    have v : ‖∫ s in Ioi (1:ℝ),g s‖ ≤ D :=
      (norm_integral_le_integral_norm _).trans (setIntegral_mono_on gi.norm h.norm measurableSet_Ioi mass)
    have sep : W t=(∫ s in Ioi (1:ℝ),g s)+t⁻¹*exp (-t)*l := by
      unfold W
      rw [←kernel_integral ht,←integral_mul_const,←integral_add gi ((kernel_summable ht).mul_const l)]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _; dsimp [g]; ring
    rw [sep,show t*((∫ s in Ioi (1:ℝ),g s)+t⁻¹*exp (-t)*l)-exp (-t)*l=t*(∫ s in Ioi (1:ℝ),g s) by field_simp; ring]
    rw [norm_mul,Real.norm_eq_abs t,abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left v ht.le
  have x0 : Tendsto (fun t : ℝ=>t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have gap : Tendsto (fun t : ℝ => t*W t-exp (-t)*l) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _))
    · filter_upwards [self_mem_nhdsWithin] with t ht using dist t ht
    · simpa using x0.mul_const D
  have base : Tendsto (fun t : ℝ=>exp (-t)*l) (𝓝[>] 0) (𝓝 l) := by simpa using (Real.continuous_exp.continuousAt.tendsto.comp x0.neg).mul_const l
  simpa using gap.add base

/-- The constant in the normalized Buchstab solution is forced by its Laplace
identity and by the logarithmic moment of the exponential law. -/
theorem normalization {ω : ℝ→ℝ} {l : ℝ} (h : IntegrableOn (fun s => ω s-l) (Ioi 1))
    (shape : ∀ t : ℝ, 0<t → exp (E1 t)=1+∫ s in Ioi (1:ℝ),exp (-(t*s))*ω s) :
    l=exp (-eulerMascheroniConstant) := by
  have x0 : Tendsto (fun t : ℝ=>t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have actual := x0.add (abelian h)
  rw [zero_add] at actual
  have e := Real.continuous_exp.continuousAt.tendsto.comp E1_constant
  apply tendsto_nhds_unique actual
  apply e.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have tp : 0<t := ht
  dsimp only [Function.comp_apply,Pi.add_apply]
  rw [Real.exp_add,Real.exp_log tp,shape t tp]
  ring

end
end LegendreP2.Buchstab
