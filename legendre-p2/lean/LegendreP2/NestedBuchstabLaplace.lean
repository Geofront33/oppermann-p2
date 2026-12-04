module

public import LegendreP2.NestedAbelian
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

@[expose] public section

open Set Filter MeasureTheory Real Topology

namespace LegendreP2.NestedBuchstabLaplace
noncomputable section

structure Data (ω : ℝ → ℝ) (B : ℝ) : Prop where
  measurable : Measurable ω
  bound : ∀ s, 1 ≤ s → 0 ≤ ω s ∧ ω s ≤ B
  equation : ∀ s, 1 ≤ s → s * ω s = 1 + ∫ u in Icc 1 (s - 1), ω u

def W (ω : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in Ioi (1 : ℝ), exp (-t*s) * ω s

private abbrev ray : Measure ℝ := volume.restrict (Ioi (1 : ℝ))
variable {ω : ℝ → ℝ} {B t : ℝ}

private theorem weight_int (h : Data ω B) (ht : 0 < t) :
    Integrable (fun s => exp (-t*s)*ω s) ray := by
  apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos ht) 1).mul_const B).mono'
    (((measurable_const.mul measurable_id).exp.mul h.measurable).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
  have hb := h.bound s (le_of_lt hs)
  change ‖exp (-t*s)*ω s‖ ≤ exp (-t*s)*B
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le hb.1)]
  exact mul_le_mul_of_nonneg_left hb.2 (exp_pos _).le

theorem W_nonneg (h : Data ω B) (t : ℝ) : 0 ≤ W ω t := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
  exact mul_nonneg (exp_pos _).le (h.bound s (le_of_lt hs)).1

theorem W_tendsto_zero (h : Data ω B) : Tendsto (W ω) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (W_nonneg h)) (g := fun t : ℝ => B / t)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hi := (integrableOn_exp_mul_Ioi (neg_neg_of_pos ht) 1).mul_const B
    calc
      W ω t ≤ ∫ s, exp (-t*s)*B ∂ray := by
        apply integral_mono_ae (weight_int h ht) hi
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
        exact mul_le_mul_of_nonneg_left (h.bound s (le_of_lt hs)).2 (exp_pos _).le
      _ = (exp (-t)*B)/t := by
        rw [integral_mul_const, integral_exp_mul_Ioi (neg_neg_of_pos ht)]
        simp only [mul_one]
        ring
      _ ≤ B/t := by
        apply div_le_div_of_nonneg_right _ ht.le
        exact mul_le_of_le_one_left ((h.bound 1 le_rfl).1.trans (h.bound 1 le_rfl).2)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))
  · exact tendsto_const_nhds.div_atTop tendsto_id

private def tri (ω : ℝ → ℝ) (t s u : ℝ) : ℝ :=
  if u + 1 ≤ s then exp (-t*s)*ω u else 0

private theorem tri_int (h : Data ω B) (ht : 0 < t) :
    Integrable (fun z : ℝ × ℝ => tri ω t z.1 z.2) (ray.prod ray) := by
  have he := integrableOn_exp_mul_Ioi (show -(t/2) < 0 by linarith) 1
  have hm : Measurable (fun z : ℝ × ℝ => tri ω t z.1 z.2) := by
    apply Measurable.ite (measurableSet_le (measurable_snd.add measurable_const) measurable_fst)
    · exact (measurable_const.mul measurable_fst).exp.mul (h.measurable.comp measurable_snd)
    · exact measurable_const
  apply (he.mul_prod (he.mul_const B)).mono' hm.aestronglyMeasurable
  have hmem : ∀ᵐ z : ℝ × ℝ ∂(ray.prod ray), z.2 ∈ Ioi (1 : ℝ) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hmem] with z hz
  have hb := h.bound z.2 (le_of_lt hz)
  have hB := hb.1.trans hb.2
  unfold tri
  split_ifs with hsu
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le hb.1)]
    have heq : exp (-t*z.1) ≤ exp (-(t/2)*z.1)*exp (-(t/2)*z.2) := by
      rw [← exp_add, exp_le_exp]
      nlinarith [mul_nonneg ht.le (show 0 ≤ z.1-z.2 by linarith)]
    simpa only [mul_assoc] using mul_le_mul heq hb.2 hb.1
      (mul_nonneg (exp_pos _).le (exp_pos _).le)
  · simp only [norm_zero]
    positivity

private theorem tri_row (ω : ℝ → ℝ) (t s : ℝ) :
    ∫ u, tri ω t s u ∂ray = exp (-t*s) * ∫ u in Icc 1 (s-1), ω u := by
  classical
  calc
    _ = ∫ u, exp (-t*s) * (Iic (s-1)).indicator ω u ∂ray := by
      apply integral_congr_ae
      filter_upwards with u
      by_cases hu : u+1≤s
      · simp [tri, hu, show u ≤ s-1 by linarith, indicator_of_mem]
      · simp [tri, hu, show ¬u ≤ s-1 by linarith]
    _ = _ := by
      rw [integral_const_mul, integral_indicator measurableSet_Iic,
        Measure.restrict_restrict measurableSet_Iic, integral_Icc_eq_integral_Ioc]
      rw [show Iic (s-1) ∩ Ioi 1 = Ioc 1 (s-1) from Set.ext (fun _ => and_comm)]

private theorem tri_col (ω : ℝ → ℝ) {t u : ℝ} (ht : 0<t) (hu : 1<u) :
    ∫ s, tri ω t s u ∂ray = (exp (-t)/t) * (exp (-t*u)*ω u) := by
  classical
  calc
    _ = ∫ s, (Ici (u+1)).indicator (fun s => exp (-t*s)) s * ω u ∂ray := by
      apply integral_congr_ae
      filter_upwards with s
      by_cases hs : u+1≤s <;> simp [tri, hs]
    _ = _ := by
      have hi : Ici (u+1) ∩ Ioi (1 : ℝ) = Ici (u+1) :=
        inter_eq_left.mpr (fun s hs => by have : u+1≤s := hs; show 1<s; linarith)
      rw [integral_mul_const, integral_indicator measurableSet_Ici,
        Measure.restrict_restrict measurableSet_Ici, hi, integral_Ici_eq_integral_Ioi,
        integral_exp_mul_Ioi (neg_neg_of_pos ht)]
      rw [show -t*(u+1) = -t+-t*u by ring, exp_add]
      ring

private theorem moment (h : Data ω B) (ht : 0 < t) :
    ∫ s, exp (-t*s)*(s*ω s) ∂ray = (exp (-t)/t)*(1+W ω t) := by
  have hi := tri_int h ht
  calc
    _ = ∫ s, exp (-t*s) + (∫ u, tri ω t s u ∂ray) ∂ray := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
      rw [h.equation s (le_of_lt hs), tri_row]
      ring
    _ = (∫ s, exp (-t*s) ∂ray) + ∫ u, (∫ s, tri ω t s u ∂ray) ∂ray := by
      rw [integral_add (integrableOn_exp_mul_Ioi (neg_neg_of_pos ht) _) hi.integral_prod_left,
        integral_integral_swap hi]
    _ = (exp (-t)/t) + ∫ u, (exp (-t)/t)*(exp (-t*u)*ω u) ∂ray := by
      rw [integral_exp_mul_Ioi (neg_neg_of_pos ht)]
      simp only [mul_one, neg_div_neg_eq]
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
      exact tri_col ω ht hu
    _ = _ := by rw [integral_const_mul]; unfold W; ring


private theorem exp_dom {t x s : ℝ} (ht : 0 < t) (hx : t/2 ≤ x) (hs : 0 ≤ s) :
    s*exp (-x*s) ≤ (t/4)⁻¹ * exp (-(t/4)*s) := by
  have hp : 0 < t/4 := by linarith
  have ha : (t/4)*s ≤ exp ((t/4)*s) := by linarith [add_one_le_exp ((t/4)*s)]
  have hb : s ≤ (t/4)⁻¹*exp ((t/4)*s) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hp]
    simpa only [mul_comm] using ha
  calc
    _ ≤ ((t/4)⁻¹*exp ((t/4)*s))*exp (-x*s) := by gcongr
    _ = (t/4)⁻¹ * exp ((t/4)*s+-x*s) := by rw [exp_add]; ring
    _ ≤ _ := by
      gcongr
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) hs]

private theorem W_derivative (h : Data ω B) (ht : 0 < t) :
    HasDerivAt (W ω) (-(exp (-t)/t)*(1+W ω t)) t := by
  let K := fun x s : ℝ => exp (-x*s)*ω s
  let D := fun x s : ℝ => -(exp (-x*s)*(s*ω s))
  let M := fun s : ℝ => ((t/4)⁻¹*exp (-(t/4)*s))*B
  have hKm (x : ℝ) : Measurable (K x) :=
    (measurable_const.mul measurable_id).exp.mul h.measurable
  have hDm : Measurable (D t) :=
    ((measurable_const.mul measurable_id).exp.mul (measurable_id.mul h.measurable)).neg
  have hi : Integrable M ray :=
    ((integrableOn_exp_mul_Ioi (show -(t/4)<0 by linarith) _).const_mul _).mul_const _
  have hd : ∀ᵐ s ∂ray, ∀ x ∈ Ioi (t/2), ‖D x s‖ ≤ M s := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    intro x hx
    have hb := h.bound s (le_of_lt hs)
    have hs' : 0 ≤ s := le_trans zero_le_one (le_of_lt hs)
    dsimp [D,M]
    rw [abs_neg,abs_of_nonneg (mul_nonneg (exp_pos _).le (mul_nonneg hs' hb.1))]
    rw [show exp (-x*s)*(s*ω s) = (s*exp (-x*s))*ω s by ring]
    exact mul_le_mul (exp_dom ht (le_of_lt hx) hs') hb.2 hb.1 (by positivity)
  have hh : ∀ᵐ s ∂ray, ∀ x ∈ Ioi (t/2), HasDerivAt (fun x => K x s) (D x s) x := by
    apply Eventually.of_forall
    intro s x _
    apply (((((hasDerivAt_id x).neg).mul_const s).exp).mul_const (ω s)).congr_deriv
    dsimp [D]
    ring
  have hd' := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioi_mem_nhds (show t/2<t by linarith))
    (Eventually.of_forall fun x => (hKm x).aestronglyMeasurable) (weight_int h ht)
    hDm.aestronglyMeasurable hd hi hh).2
  apply hd'.congr_deriv
  dsimp [D]
  rw [integral_neg, moment h ht]
  ring

/-- Laplace identity for a bounded nonnegative solution of Buchstab's integral equation. -/
theorem transform_eq (h : Data ω B) (ht : 0 < t) :
    log (1+W ω t) = ∫ x in Ioi t, exp (-x)/x := by
  let g := fun x => log (1+W ω x)
  have hg : Tendsto g atTop (𝓝 0) := by
    have hw := tendsto_const_nhds.add (W_tendsto_zero h) (a := (1:ℝ))
    simpa [g,Function.comp_def] using (Real.continuousAt_log (by norm_num : (1:ℝ)+0≠0)).tendsto.comp hw
  have hdiff (x : ℝ) (hx : x ∈ Ici t) : HasDerivAt g (-(exp (-x)/x)) x := by
    have hp := ht.trans_le hx
    have hn : 1+W ω x≠0 := by linarith [W_nonneg h x]
    apply (((W_derivative h hp).const_add 1).log hn).congr_deriv
    field_simp
  have hx : ∀ x ∈ Ioi t, -(exp (-x)/x) ≤ 0 :=
    fun x hx => neg_nonpos.mpr (div_nonneg (exp_pos _).le (ht.trans hx).le)
  have H := integral_Ioi_of_hasDerivAt_of_nonpos' hdiff hx hg
  rw [integral_neg, zero_sub] at H
  exact neg_injective H.symm

theorem exponential_shape (h : Data ω B) (ht : 0 < t) :
    exp (Buchstab.E1 t) = 1 + ∫ s in Ioi (1:ℝ), exp (-(t*s))*ω s := by
  have e := transform_eq h ht
  change log (1+W ω t) = Buchstab.E1 t at e
  rw [← e, exp_log (by linarith [W_nonneg h t] : 0<1+W ω t)]
  simp only [W, neg_mul]

theorem limit_normalization (h : Data ω B) {l : ℝ}
    (hlim : IntegrableOn (fun s => ω s-l) (Ioi 1)) :
    l = exp (-eulerMascheroniConstant) :=
  Buchstab.normalization hlim fun _ ht => exponential_shape h ht

end
end LegendreP2.NestedBuchstabLaplace
