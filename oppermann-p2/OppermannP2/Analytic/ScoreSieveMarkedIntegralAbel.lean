import OppermannP2.Analytic.ScoreSieveMarkedIntegral
import OppermannP2.Analytic.ExplicitPrimeEstimates

namespace OppermannP2.ScoreSieveMarked

open Finset Set Real MeasureTheory
open LegendreP2.Cutpoints (term cumulative)
open LegendreP2.DusartReduction (D)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (reciprocalRadius reciprocal_difference)
open scoped Interval

noncomputable section

def primeBand (a b : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime

theorem mem_primeBand {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {p : ℕ} :
    p ∈ primeBand a b ↔ p.Prime ∧ a < p ∧ (p : ℝ) ≤ b := by
  simp only [primeBand, mem_filter, Finset.mem_Ioc, Nat.floor_lt ha, Nat.le_floor_iff hb]
  tauto

private def primeMass (x : ℝ) : ℝ := cumulative ⌊x⌋₊

private theorem monotone_primeMass : Monotone primeMass := by
  intro x y h
  apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ (Nat.floor_mono h)))
  intro p _ _
  unfold term
  split <;> positivity

/-- A decreasing smooth weight pays at most its left-endpoint value times the
anchored reciprocal-prime error. The bound applies to arbitrarily wide bands. -/
theorem weighted_primeBand_le (theta : Theta4) {a b : ℝ}
    (ha : 2 ≤ a) (hab : a ≤ b) (hloga : 4 ≤ log a)
    {w dw : ℝ → ℝ} (hw : ∀ t ∈ Set.Icc a b, HasDerivAt w (dw t) t)
    (hc : ContinuousOn dw (uIcc a b)) (hs : ∀ t ∈ Set.Icc a b, dw t ≤ 0)
    (hb : 0 ≤ w b) :
    (∑ p ∈ primeBand a b, w p / p) ≤
      (∫ t in a..b, w t * (t * log t)⁻¹) + w a * reciprocalRadius (log a) := by
  have hI : uIcc a b = Set.Icc a b := uIcc_of_le hab
  have ha₁ : 1 < a := by linarith
  have hap : 0 < a := by linarith
  have hp {t : ℝ} (ht : t ∈ Set.Icc a b) : 0 < t := hap.trans_le ht.1
  have hl {t : ℝ} (ht : t ∈ Set.Icc a b) : 0 < log t :=
    log_pos (ha₁.trans_le ht.1)
  let R := reciprocalRadius (log a)
  let upper (t : ℝ) := primeMass a + R + (log (log t) - log (log a))
  let mainDensity (t : ℝ) := (t * log t)⁻¹
  have hUpper (t : ℝ) (ht : t ∈ Set.Icc a b) : primeMass t ≤ upper t := by
    have h := (abs_le.mp (reciprocal_difference theta ha hloga ht.1)).2
    dsimp [D, upper, R, primeMass] at h ⊢
    linarith only [h]
  have hder (t : ℝ) (ht : t ∈ Set.Icc a b) : HasDerivAt upper (mainDensity t) t := by
    have hd := ((hasDerivAt_log (hp ht).ne').log (hl ht).ne').sub_const (log (log a))
    convert hd.const_add (primeMass a + R) using 1
    dsimp only [mainDensity]
    ring
  have hdu : ContinuousOn mainDensity (uIcc a b) := by
    rw [hI]
    have hlog : ContinuousOn log (Set.Icc a b) :=
      Real.continuousOn_log.mono fun t ht => (hp ht).ne'
    exact (continuousOn_id.mul hlog).inv₀ fun t ht => mul_ne_zero (hp ht).ne' (hl ht).ne'
  have hDw : IntegrableOn (deriv w) (Set.Icc a b) := by
    apply (hc.mono (by rw [hI])).congr (fun t ht => (hw t ht).deriv) |>.integrableOn_Icc
  have hAbel := sum_mul_eq_sub_sub_integral_mul term hap.le hab
    (fun t ht => (hw t ht).differentiableAt) hDw
  have hcum (t : ℝ) : (∑ p ∈ Finset.Icc 0 ⌊t⌋₊, term p) = primeMass t := by
    simp [primeMass, cumulative, Nat.range_succ_eq_Icc_zero]
  simp only [hcum] at hAbel
  rw [← intervalIntegral.integral_of_le hab] at hAbel
  have hint : (∫ t in a..b, deriv w t * primeMass t) = ∫ t in a..b, dw t * primeMass t := by
    apply intervalIntegral.integral_congr
    intro t ht
    change deriv w t * primeMass t = dw t * primeMass t
    rw [(hw t (hI ▸ ht)).deriv]
  rw [hint] at hAbel
  have hsum : (∑ p ∈ primeBand a b, w p / p) =
      ∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, w p * term p := by
    unfold primeBand
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases h : p.Prime <;> simp [term, h, div_eq_mul_inv]
  rw [hsum, hAbel]
  have hcUpper : ContinuousOn upper (uIcc a b) :=
    fun t ht => (hder t (hI ▸ ht)).continuousAt.continuousWithinAt
  have hcW : ContinuousOn w (uIcc a b) :=
    fun t ht => (hw t (hI ▸ ht)).continuousAt.continuousWithinAt
  have hInt : (∫ t in a..b, dw t * upper t) ≤ ∫ t in a..b, dw t * primeMass t := by
    apply intervalIntegral.integral_mono_on hab (hc.mul hcUpper).intervalIntegrable
      (monotone_primeMass.intervalIntegrable.continuousOn_mul hc)
    intro t ht
    exact mul_le_mul_of_nonpos_left (hUpper t ht) (hs t ht)
  have hIoo {t : ℝ} (ht : t ∈ Set.Ioo (min a b) (max a b)) : t ∈ Set.Icc a b := by
    rw [min_eq_left hab, max_eq_right hab] at ht
    exact Set.Ioo_subset_Icc_self ht
  have hParts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hcW hcUpper
    (fun t ht => hw t (hIoo ht)) (fun t ht => hder t (hIoo ht))
    hc.intervalIntegrable hdu.intervalIntegrable
  have hE := mul_le_mul_of_nonneg_left (hUpper b ⟨hab, le_rfl⟩) hb
  have hstart : upper a = primeMass a + R := by simp [upper]
  rw [hstart] at hParts
  dsimp only [mainDensity, R] at hParts
  linarith only [hE, hInt, hParts]

/-- Apply the anchored bound in physical coordinates and substitute
`t = log x / L`. -/
theorem weighted_log_band_le (theta : Theta4) {L i j : ℝ}
    (hL : 0 < L) (hi : 0 < i) (hij : i ≤ j) (hanchor : 4 ≤ i * L)
    {w dw : ℝ → ℝ} (hw : ∀ t ∈ Set.Icc i j, HasDerivAt w (dw t) t)
    (hc : ContinuousOn dw (Set.Icc i j)) (hs : ∀ t ∈ Set.Icc i j, dw t ≤ 0)
    (hb : 0 ≤ w j) :
    (∑ p ∈ primeBand (exp (i * L)) (exp (j * L)), w (log p / L) / p) ≤
      (∫ t in i..j, w t / t) + w i * reciprocalRadius (i * L) := by
  let a := exp (i * L)
  let b := exp (j * L)
  have ha : 2 ≤ a := by
    dsimp only [a]
    have h := Real.add_one_le_exp (i * L)
    linarith only [h, hanchor]
  have hab : a ≤ b := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hij hL.le)
  have hp (t : ℝ) (ht : t ∈ uIcc a b) : 0 < t :=
    (exp_pos _).trans_le ((uIcc_of_le hab ▸ ht : t ∈ Set.Icc a b).1)
  let changeVar (t : ℝ) := log t / L
  let changeDeriv (t : ℝ) := t⁻¹ / L
  have ha' : changeVar a = i := by dsimp [changeVar, a]; rw [log_exp]; field_simp
  have hb' : changeVar b = j := by dsimp [changeVar, b]; rw [log_exp]; field_simp
  have hmem (t : ℝ) (ht : t ∈ uIcc a b) : changeVar t ∈ Set.Icc i j := by
    have ht' : t ∈ Set.Icc a b := uIcc_of_le hab ▸ ht
    rw [← ha', ← hb']
    exact ⟨div_le_div_of_nonneg_right (log_le_log (exp_pos _) ht'.1) hL.le,
      div_le_div_of_nonneg_right (log_le_log (hp t ht) ht'.2) hL.le⟩
  have hvar (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt changeVar (changeDeriv t) t :=
    (hasDerivAt_log (hp t ht).ne').div_const L
  have hcVar : ContinuousOn changeVar (uIcc a b) :=
    fun t ht => (hvar t ht).continuousAt.continuousWithinAt
  have hcDeriv : ContinuousOn changeDeriv (uIcc a b) :=
    (continuousOn_id.inv₀ fun t ht => (hp t ht).ne').div_const L
  let physicalWeight (t : ℝ) := w (changeVar t)
  let physicalDeriv (t : ℝ) := dw (changeVar t) * changeDeriv t
  have hpw (t : ℝ) (ht : t ∈ Set.Icc a b) : HasDerivAt physicalWeight (physicalDeriv t) t := by
    have htu : t ∈ uIcc a b := (uIcc_of_le hab).symm ▸ ht
    exact (hw _ (hmem t htu)).comp t (hvar t htu)
  have hpc : ContinuousOn physicalDeriv (uIcc a b) :=
    (hc.comp hcVar hmem).mul hcDeriv
  have hps (t : ℝ) (ht : t ∈ Set.Icc a b) : physicalDeriv t ≤ 0 := by
    have htu : t ∈ uIcc a b := (uIcc_of_le hab).symm ▸ ht
    apply mul_nonpos_of_nonpos_of_nonneg (hs _ (hmem t htu))
    exact div_nonneg (inv_nonneg.mpr (hp t htu).le) hL.le
  have hAtB : 0 ≤ physicalWeight b := by simpa only [physicalWeight, hb'] using hb
  have hlogA : 4 ≤ log a := by simpa [a] using hanchor
  have h := weighted_primeBand_le theta ha hab hlogA hpw hpc hps hAtB
  have hcontW : ContinuousOn w (Set.Icc i j) :=
    fun t ht => (hw t ht).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun t => w t / t) (changeVar '' uIcc a b) := by
    apply (hcontW.div continuousOn_id (fun t ht => (hi.trans_le ht.1).ne')).mono
    rintro _ ⟨t, ht, rfl⟩
    exact hmem t ht
  have sub := intervalIntegral.integral_comp_mul_deriv' hvar hcDeriv hcont
  rw [ha', hb'] at sub
  have he : (∫ t in a..b, physicalWeight t * (t * log t)⁻¹) =
      ∫ t in i..j, w t / t := by
    rw [← sub]
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp [physicalWeight, changeVar, changeDeriv, Function.comp]
    have hlt : 0 < log t :=
      (show (0 : ℝ) < 4 by norm_num).trans_le (hlogA.trans
        (log_le_log (exp_pos _) (uIcc_of_le hab ▸ ht : t ∈ Set.Icc a b).1))
    field_simp
  have hAtA : physicalWeight a = w i := congrArg w ha'
  rw [he, hAtA] at h
  simpa only [a, b, physicalWeight, changeVar, log_exp] using h

end

end OppermannP2.ScoreSieveMarked
