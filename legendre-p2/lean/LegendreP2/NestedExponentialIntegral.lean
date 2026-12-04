module

public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace LegendreP2.Buchstab
open Filter Real Set MeasureTheory Topology
noncomputable section

def E1 (t : ℝ) := ∫ x in Ioi t, exp (-x)/x
def density (x : ℝ) := log x*exp (-x)

/-- The logarithmic moment of the exponential law, from Γ′(1). -/
theorem logarithmic_moment : (∫ x in Ioi 0, density x) = -eulerMascheroniConstant := by
  have eqn : Complex.Gamma =ᶠ[𝓝 (1:ℂ)] Complex.GammaIntegral := by
    filter_upwards [(Complex.continuous_re.tendsto (1:ℂ)) (Ioi_mem_nhds (by norm_num : 0<(1:ℂ).re))] with z hz
    exact Complex.Gamma_eq_integral hz
  have h := (Complex.hasDerivAt_GammaIntegral (s:=1) (by norm_num)).congr_of_eventuallyEq eqn
  have val := h.unique Complex.hasDerivAt_Gamma_one
  simp only [sub_self,Complex.cpow_zero,one_mul] at val
  simp only [←Complex.ofReal_mul] at val
  change (∫ x in Ioi 0, (density x:ℂ)) = _ at val
  rw [integral_complex_ofReal] at val
  exact_mod_cast val

private theorem moment_integrable : IntegrableOn density (Ioi 0) := by
  by_contra no
  have h := logarithmic_moment
  rw [integral_undef no] at h
  linarith only [Real.one_half_lt_eulerMascheroniConstant,h]

private theorem endpoint {t : ℝ} (ht : 0<t) :
    E1 t+log t = (∫ x in Ioi t, density x)+(1-exp (-t))*log t := by
  let f := fun x : ℝ => exp (-x)*log x
  let v := fun x : ℝ => exp (-x)/x-density x
  have der (x : ℝ) (hx : x∈Ici t) : HasDerivAt f (v x) x := by
    have p := ht.trans_le hx.out
    convert ((((hasDerivAt_id x).neg.exp).mul (Real.hasDerivAt_log p.ne'))) using 1 <;> try rfl
    unfold v density; dsimp; ring
  have dom := moment_integrable.mono_set (Ioi_subset_Ioi ht.le)
  have m : IntegrableOn (fun x : ℝ => exp (-x)/x) (Ioi t) := by
    apply ((integrableOn_exp_neg_Ioi t).mul_const t⁻¹).mono' ((Real.measurable_exp.comp measurable_id.neg).div measurable_id).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi t))] with x hx
    change ‖exp (-x)/x‖ ≤ exp (-x)*t⁻¹
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (exp_pos _).le (ht.trans hx.out).le),div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ ht hx.out.le) (exp_pos _).le
  have lim : Tendsto f atTop (𝓝 0) := by
    apply squeeze_zero' (g:=fun x : ℝ=>x^1*exp (-x))
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx using mul_nonneg (exp_pos _).le (log_nonneg hx)
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      dsimp [f]; rw [pow_one,mul_comm]
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      linarith only [log_le_sub_one_of_pos (by linarith : 0<x)]
    · exact tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have result := integral_Ioi_of_hasDerivAt_of_tendsto' der (m.sub dom) lim
  dsimp [v,f] at result
  rw [integral_sub m dom] at result
  unfold E1
  linarith only [result]

private theorem moment_tail : Tendsto (fun t : ℝ => ∫ x in Ioi t, density x)
    (𝓝[>] 0) (𝓝 (-eulerMascheroniConstant)) := by
  let f : ℝ→ℝ := (Ioi (0:ℝ)).indicator density
  have fi : Integrable f := (integrable_indicator_iff measurableSet_Ioi).mpr moment_integrable
  have ct := (intervalIntegral.continuous_primitive (fun a b => fi.intervalIntegrable) 0).continuousAt (x:=0)
  have t : Tendsto (fun b => ∫ x in (0:ℝ)..b, f x) (𝓝[>] 0) (𝓝 0) := by
    simpa using ct.tendsto.mono_left nhdsWithin_le_nhds
  have tr := t.const_sub (-eulerMascheroniConstant)
  rw [sub_zero] at tr
  apply tr.congr'
  filter_upwards [self_mem_nhdsWithin] with b hb
  have bp : 0<b := hb
  have v := intervalIntegral.integral_interval_add_Ioi moment_integrable (moment_integrable.mono_set (Ioi_subset_Ioi bp.le))
  rw [logarithmic_moment] at v
  have q : (∫ x in (0:ℝ)..b, f x)=∫ x in 0..b,density x := by
    rw [intervalIntegral.integral_of_le bp.le,intervalIntegral.integral_of_le bp.le]
    exact setIntegral_congr_fun measurableSet_Ioc (fun x hx => indicator_of_mem hx.1 _)
  linarith only [v,q]

/-- The constant term of E₁(t) at the origin. -/
theorem E1_constant : Tendsto (fun t : ℝ => E1 t+log t) (𝓝[>] 0) (𝓝 (-eulerMascheroniConstant)) := by
  have small : Tendsto (fun t : ℝ => (1-exp (-t))*log t) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _=> norm_nonneg _)) (g:=fun t : ℝ => ‖log t*t‖)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have p : 0<t := ht
      have g : 0≤1-exp (-t) := by linarith only [Real.exp_le_one_iff.mpr (neg_nonpos.mpr p.le)]
      rw [norm_mul,norm_mul,mul_comm ‖log t‖,Real.norm_eq_abs (1-exp (-t)),abs_of_nonneg g,Real.norm_eq_abs t,abs_of_pos p]
      exact mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (-t)]) (norm_nonneg _)
    · have v := (tendsto_log_mul_rpow_nhdsGT_zero (r:=1) zero_lt_one).norm
      simpa using v
  have whole := moment_tail.add small
  simp only [add_zero] at whole
  apply whole.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht using (endpoint ht).symm

end
end LegendreP2.Buchstab
