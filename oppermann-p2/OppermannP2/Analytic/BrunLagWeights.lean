import OppermannP2.Analytic.BrunLag
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The square-root and reciprocal square-root lag weights in dyadic differencing. -/

namespace OppermannP2.BrunLag

open Real Finset intervalIntegral
open MeasureTheory (volume)
open scoped BigOperators

noncomputable section

/-- The positive-exponent weight in the triangular lag sum. -/
def positiveWeight (R x : ℝ) : ℝ := (1 - x / R) * Real.sqrt (x / R)

/-- The negative-exponent weight in the triangular lag sum. -/
def negativeWeight (R x : ℝ) : ℝ := (1 - x / R) / Real.sqrt x

private theorem unit_positive_eq {x : ℝ} (hx : 0 ≤ x) :
    positiveWeight 1 x = Real.sqrt x - x ^ (3/2 : ℝ) := by
  unfold positiveWeight
  rw [div_one, show (3/2 : ℝ) = 1 + 1/2 by norm_num,
    Real.rpow_add' hx (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
  ring

private theorem concave_unit_positive : ConcaveOn ℝ (Set.Ici 0) (positiveWeight 1) := by
  have h := Real.strictConcaveOn_sqrt.concaveOn.sub (convexOn_rpow (p := 3/2)
    (by norm_num))
  exact h.congr fun x hx ↦ (unit_positive_eq hx).symm

private theorem concave_positive {R : ℝ} (hR : 0 < R) :
    ConcaveOn ℝ (Set.Ici 0) (positiveWeight R) := by
  let g : ℝ →ₗ[ℝ] ℝ := R⁻¹ • LinearMap.id
  have preimage : g ⁻¹' Set.Ici 0 = Set.Ici 0 := by
    ext x
    change (0 ≤ R⁻¹ * x) ↔ 0 ≤ x
    exact mul_nonneg_iff_of_pos_left (inv_pos.mpr hR)
  have h := concave_unit_positive.comp_linearMap g
  rw [preimage] at h
  convert h using 1
  funext x
  simp [positiveWeight, g, div_eq_mul_inv, mul_comm]

private theorem positive_nonnegative {R x : ℝ} (hR : 0 < R) (hxR : x ≤ R) :
    0 ≤ positiveWeight R x :=
  mul_nonneg (sub_nonneg.mpr ((div_le_one hR).mpr hxR)) (Real.sqrt_nonneg _)

private theorem positive_cap {R x : ℝ} (hR : 0 < R) (hx : 0 ≤ x) (hxR : x ≤ R) :
    positiveWeight R x ≤ 385 / 1000 := by
  let u := x / R
  have hu : 0 ≤ u := div_nonneg hx hR.le
  have hu' : u ≤ 1 := (div_le_one hR).mpr hxR
  have hfactor := mul_nonneg (sq_nonneg (3 * u - 1)) (show 0 ≤ 4 - 3*u by linarith)
  have ident : (3*u-1)^2*(4-3*u) = 4 - 27*((1-u)^2*u) := by ring
  rw [ident] at hfactor
  have key : (positiveWeight R x)^2 ≤ 4/27 := by
    change ((1-u)*Real.sqrt u)^2 ≤ 4/27
    rw [mul_pow, Real.sq_sqrt hu]
    linarith
  nlinarith only [key, positive_nonnegative hR hxR, sq_nonneg (positiveWeight R x - 385/1000)]

private theorem integral_positive {R : ℝ} (hR : 0 < R) :
    (∫ x in (0 : ℝ)..R, positiveWeight R x) = (4/15) * R := by
  have unit : (∫ x in (0 : ℝ)..1, positiveWeight 1 x) = 4/15 := by
    rw [integral_congr (g := fun x ↦ x ^ (1/2 : ℝ) - x ^ (3/2 : ℝ)) (by
      intro x hx
      rw [Set.uIcc_of_le zero_le_one] at hx
      simpa only [Real.sqrt_eq_rpow] using unit_positive_eq hx.1)]
    rw [integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    rw [integral_rpow (Or.inl (by norm_num)), integral_rpow (Or.inl (by norm_num))]
    norm_num [Real.zero_rpow]
  have change_scale := integral_comp_div (a := 0) (b := R) (f := positiveWeight 1) hR.ne'
  simp only [zero_div, div_self hR.ne', smul_eq_mul, unit] at change_scale
  unfold positiveWeight at change_scale ⊢
  simp only [div_one] at change_scale
  linarith

private theorem linear_chord_integral (F : ℝ → ℝ) (a : ℝ) :
    (∫ x in a..a+1, (a+1-x)*F a + (x-a)*F (a+1)) = (F a + F (a+1)) / 2 := by
  have h₁ : IntervalIntegrable (fun x : ℝ ↦ a+1-x) volume a (a+1) :=
    (continuous_const.sub continuous_id).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun x : ℝ ↦ x-a) volume a (a+1) :=
    (continuous_id.sub continuous_const).intervalIntegrable _ _
  rw [integral_add (h₁.mul_const _) (h₂.mul_const _), integral_mul_const, integral_mul_const,
    integral_sub (f := fun _ ↦ a+1) (g := fun x ↦ x)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
    integral_sub (f := fun x ↦ x) (g := fun _ ↦ a)
      (continuous_id.intervalIntegrable _ _) intervalIntegrable_const,
    integral_const, integral_const, integral_id]
  simp only [smul_eq_mul]
  ring

private theorem chord_le_integral {F : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hconc : ConcaveOn ℝ (Set.Ici 0) F) (hcontinuous : Continuous F) :
    (F a + F (a+1))/2 ≤ ∫ x in a..a+1, F x := by
  rw [← linear_chord_integral F a]
  apply integral_mono_on (by linarith)
    (by apply Continuous.intervalIntegrable; fun_prop) (hcontinuous.intervalIntegrable _ _)
  intro x hx
  have hx₁ : 0 ≤ a+1-x := sub_nonneg.mpr hx.2
  have hx₂ : 0 ≤ x-a := sub_nonneg.mpr hx.1
  have h := hconc.2 (show a ∈ Set.Ici 0 from ha) (show a+1 ∈ Set.Ici 0 by simp; linarith)
    hx₁ hx₂ (show (a+1-x)+(x-a)=1 by ring)
  simp only [smul_eq_mul] at h
  rwa [show (a+1-x)*a+(x-a)*(a+1)=x by ring] at h

/-- Unit mesh trapezoidal comparison for the positive lag weight. -/
theorem sum_positive_weight_le {R : ℕ} (hR : 0 < R) :
    ∑ k ∈ Ico 1 R, positiveWeight R k ≤ (4/15) * (R : ℝ) := by
  let F := positiveWeight (R : ℝ)
  have hreal : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have h₀ : F 0 = 0 := by simp [F, positiveWeight]
  have h₁ : F R = 0 := by simp [F, positiveWeight, hreal.ne']
  have hcont : Continuous F := by unfold F positiveWeight; fun_prop
  have hi (k : ℕ) : IntervalIntegrable F volume (k : ℝ) (k + 1 : ℕ) :=
    hcont.intervalIntegrable _ _
  have comparison : ∀ k : ℕ, k ∈ range R →
      (F k + F (k + 1 : ℕ)) / 2 ≤ ∫ x in (k:ℝ)..(k+1:ℕ), F x := by
    intro k _
    rw [Nat.cast_add, Nat.cast_one]
    exact chord_le_integral (Nat.cast_nonneg _) (concave_positive hreal) hcont
  have hsum := sum_le_sum comparison
  rw [sum_integral_adjacent_intervals (fun k _ ↦ hi k)] at hsum
  simp only [Nat.cast_zero] at hsum
  rw [integral_positive hreal] at hsum
  have forward : ∑ k ∈ range R, F (k + 1 : ℕ) = ∑ k ∈ Ico 1 R, F k := by
    have map_eq : (range R).image (fun k ↦ k + 1) = Ico 1 (R + 1) := by
      ext k
      simp only [mem_image, mem_range, mem_Ico]
      constructor
      · rintro ⟨k, hk, rfl⟩
        omega
      · intro hk
        exact ⟨k-1, by omega, by omega⟩
    rw [← sum_image (f := fun k : ℕ ↦ F k) (fun i _ j _ hij ↦ by omega), map_eq,
      sum_Ico_succ_top hR (fun k ↦ F k), h₁, add_zero]
  have backward : ∑ k ∈ range R, F k = ∑ k ∈ Ico 1 R, F k := by
    rw [← Nat.Ico_zero_eq_range, ← sum_Ico_consecutive (fun k ↦ F k) (Nat.zero_le 1) hR]
    simp [Nat.Ico_succ_singleton, h₀]
  simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib, forward, backward] at hsum
  change (∑ k ∈ Ico 1 R, F k) ≤ _
  linarith

private theorem positive_shape {R : ℝ} (hR : 0 < R) {x y z : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) :
    min (positiveWeight R x) (positiveWeight R z) ≤ positiveWeight R y := by
  let t := min (positiveWeight R x) (positiveWeight R z)
  let s := {x ∈ Set.Ici (0 : ℝ) | t ≤ positiveWeight R x}
  have hs : Convex ℝ s := (concave_positive hR).convex_ge t
  have hxs : x ∈ s := ⟨hx, min_le_left _ _⟩
  have hzs : z ∈ s := ⟨hx.trans (hxy.trans hyz), min_le_right _ _⟩
  exact (hs.ordConnected.out hxs hzs ⟨hxy, hyz⟩).2

private theorem negative_nonnegative {R x : ℝ} (hR : 0 < R) (hxR : x ≤ R) :
    0 ≤ negativeWeight R x :=
  div_nonneg (sub_nonneg.mpr ((div_le_one hR).mpr hxR)) (Real.sqrt_nonneg _)

private theorem negative_antitone {R : ℝ} (hR : 0 < R) :
    AntitoneOn (negativeWeight R) (Set.Ioc 0 R) := by
  intro x hx y hy hxy
  unfold negativeWeight
  apply div_le_div₀
  · exact sub_nonneg.mpr ((div_le_one hR).mpr hx.2)
  · exact sub_le_sub_left (div_le_div_of_nonneg_right hxy hR.le) _
  · exact Real.sqrt_pos.mpr hx.1
  · exact Real.sqrt_le_sqrt hxy

private theorem negative_eq_rpow {R x : ℝ} (hx : 0 ≤ x) :
    negativeWeight R x = x ^ (-1/2 : ℝ) - (1/R) * x ^ (1/2 : ℝ) := by
  obtain rfl | hx := eq_or_lt_of_le hx
  · norm_num [negativeWeight, Real.zero_rpow]
  have hroot := Real.sqrt_pos.mpr hx
  unfold negativeWeight
  rw [show (-1/2 : ℝ) = -(1/2) by ring, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
  rw [div_eq_mul_inv, sub_mul, one_mul]
  have eq : x / R * (Real.sqrt x)⁻¹ = (1/R) * Real.sqrt x := by
    by_cases h : R = 0
    · simp [h]
    field_simp [hroot.ne', h]
    nlinarith only [Real.sq_sqrt hx.le]
  rw [eq]

private theorem negative_integrable {R a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    IntervalIntegrable (negativeWeight R) volume a b := by
  refine ((intervalIntegrable_rpow' (r := -1/2) (by norm_num)).sub
    ((intervalIntegrable_rpow' (r := 1/2) (by norm_num)).const_mul (1/R))).congr ?_
  intro x hx
  rw [Set.uIoc_of_le hb] at hx
  exact (negative_eq_rpow (ha.trans hx.1.le)).symm

private theorem integral_negative {R : ℝ} (hR : 0 < R) :
    (∫ x in (0 : ℝ)..R, negativeWeight R x) = (4/3) * Real.sqrt R := by
  rw [integral_congr (g := fun x ↦ x ^ (-1/2 : ℝ) - (1/R) * x ^ (1/2 : ℝ)) (by
    intro x hx
    rw [Set.uIcc_of_le hR.le] at hx
    exact negative_eq_rpow hx.1)]
  rw [integral_sub (intervalIntegrable_rpow' (by norm_num))
    ((intervalIntegrable_rpow' (by norm_num)).const_mul _), integral_const_mul,
    integral_rpow (Or.inl (by norm_num)), integral_rpow (Or.inl (by norm_num))]
  norm_num [Real.zero_rpow]
  rw [show (3/2 : ℝ) = 1+1/2 by ring, Real.rpow_add hR, Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  field_simp [hR.ne']
  ring

/-- The negative lag sum from the first integer after `S`, including the
zero weight at the right endpoint. -/
theorem sum_negative_weight_le {S R : ℕ} (hSR : S ≤ R) (hR : 0 < R) :
    ∑ k ∈ Icc (S+1) R, negativeWeight R k ≤ (4/3) * Real.sqrt R := by
  let F := negativeWeight (R : ℝ)
  have hreal : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hSR' : (S : ℝ) ≤ R := Nat.cast_le.mpr hSR
  let N := R-S
  have end_eq : (S : ℝ) + (N : ℝ) = R := by
    dsimp only [N]
    rw [Nat.cast_sub hSR]
    ring
  have hanti : AntitoneOn F (Set.Ioc (S : ℝ) ((S : ℝ)+(N : ℝ))) := by
    rw [end_eq]
    exact (negative_antitone hreal).mono (fun x hx ↦ ⟨(Nat.cast_nonneg S).trans_lt hx.1, hx.2⟩)
  have hint : MeasureTheory.IntegrableOn F (Set.Icc (S:ℝ) ((S:ℝ)+(N:ℝ))) := by
    rw [end_eq, integrableOn_Icc_iff_integrableOn_Ioc]
    exact (negative_integrable (Nat.cast_nonneg S) hSR').1
  have count := hanti.sum_le_integral_of_integrableOn hint
  rw [end_eq] at count
  simp only [← Nat.cast_add] at count
  have heq : (range N).image (fun k ↦ S+(k+1)) = Icc (S+1) R := by
    ext k
    simp only [mem_image, mem_range, mem_Icc, N]
    constructor
    · rintro ⟨i, hi, rfl⟩
      omega
    · intro hk
      exact ⟨k-(S+1), by omega, by omega⟩
  rw [← sum_image (f := fun k : ℕ ↦ F k) (fun i _ j _ hij ↦ by omega), heq] at count
  · have a : (∫ x in (0 : ℝ)..(S : ℝ), F x) + ∫ x in (S : ℝ)..(R : ℝ), F x =
        ∫ x in (0 : ℝ)..(R : ℝ), F x :=
      integral_add_adjacent_intervals (negative_integrable le_rfl (Nat.cast_nonneg S))
        (negative_integrable (Nat.cast_nonneg S) hSR')
    have b : 0 ≤ ∫ x in (0 : ℝ)..(S : ℝ), F x :=
      integral_nonneg (Nat.cast_nonneg S) (fun x hx ↦ negative_nonnegative hreal (hx.2.trans hSR'))
    have c := integral_negative hreal
    change (∫ x in (0 : ℝ)..(R : ℝ), F x) = _ at c
    exact count.trans (by linarith)

private theorem positive_sum_closed_le {R : ℕ} (hR : 0 < R) :
    ∑ k ∈ Icc 1 R, positiveWeight R k ≤ (4/15) * (R : ℝ) := by
  have hsplit : Icc 1 R = Ico 1 (R+1) := by ext k; simp
  rw [hsplit, sum_Ico_succ_top hR]
  have hzero : positiveWeight R R = 0 := by simp [positiveWeight, (Nat.cast_pos.mpr hR : (0 : ℝ) < R).ne']
  simpa only [hzero, add_zero] using sum_positive_weight_le hR

/-- Positive triangular lag bound from a uniform bound on contiguous counts. -/
theorem positive_weighted_count_le {a : Finset ℕ} {R : ℕ} (hR : 0 < R)
    (ha : a ⊆ Icc 1 R) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hcount : ∀ i j, 1 ≤ i → i ≤ j → j ≤ R →
      ((a ∩ Icc i j).card : ℝ) ≤ α * (Icc i j).card + β) :
    ∑ k ∈ a, positiveWeight R k ≤ α * ((4/15) * R) + β * (385/1000) := by
  have hp : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  apply le_trans (weighted_count_interval_le a (fun k ↦ positiveWeight R k) ha hβ (M := 385/1000) (by norm_num)
    ?_ ?_ hcount)
  · gcongr
    exact positive_sum_closed_le hR
  · intro k hk
    have hkR : (k : ℝ) ≤ R := Nat.cast_le.mpr (mem_Icc.mp hk).2
    exact ⟨positive_nonnegative hp hkR, positive_cap hp (Nat.cast_nonneg _) hkR⟩
  · intro i j k _ _ hij hjk
    exact positive_shape hp (Nat.cast_nonneg i) (Nat.cast_le.mpr hij) (Nat.cast_le.mpr hjk)

private theorem sum_even_lags_le {a : Finset ℕ} {N : ℕ} (ha : a ⊆ Icc 1 (2*N))
    (heven : ∀ k ∈ a, Even k) (f : ℕ → ℝ) (hf : ∀ k ∈ Icc 1 (2*N), 0 ≤ f k) :
    ∑ k ∈ a, f k ≤ ∑ k ∈ Icc 1 N, f (2*k) := by
  have injective : Function.Injective (fun k : ℕ ↦ 2*k) := fun i j h ↦ by change 2*i=2*j at h; omega
  rw [← sum_image (fun i _ j _ hij ↦ injective hij)]
  apply sum_le_sum_of_subset_of_nonneg (s := a)
  · intro k hk
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp (ha hk)
    obtain ⟨j, rfl⟩ := heven k hk
    exact mem_image.mpr ⟨j, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk _
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    exact hf _ (mem_Icc.mpr ⟨by have := (mem_Icc.mp hj).1; omega,
      by have := (mem_Icc.mp hj).2; omega⟩)

private theorem sum_inv_even_root_le (N : ℕ) :
    ∑ k ∈ Icc 1 N, (Real.sqrt (2*(k:ℝ)))⁻¹ ≤ Real.sqrt (2*N) := by
  let g : ℕ → ℝ := fun k ↦ Real.sqrt (2*(k:ℝ))
  have hstep (k : ℕ) : (g (k+1))⁻¹ ≤ g (k+1) - g k := by
    have hpos : 0 < g (k+1) := by dsimp [g]; positivity
    have hkle : g k ≤ g (k+1) := Real.sqrt_le_sqrt (by push_cast; linarith)
    have hsq (j : ℕ) : (g j)^2 = 2*j := Real.sq_sqrt (by positivity)
    have htel : 2 ≤ (g (k+1) - g k) * (g (k+1) + g k) := by
      have cast_succ : ((k+1 : ℕ) : ℝ) = (k:ℝ)+1 := Nat.cast_add_one k
      nlinarith only [hsq (k+1), hsq k, cast_succ]
    have hu : (g (k+1) - g k) * (g (k+1) + g k) ≤
        (g (k+1) - g k) * (2 * g (k+1)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hkle]) (sub_nonneg.mpr hkle)
    rw [← one_div, div_le_iff₀ hpos]
    nlinarith only [htel, hu]
  have heq : (range N).image (fun k ↦ k+1) = Icc 1 N := by
    ext k
    simp only [mem_image, mem_range, mem_Icc]
    constructor
    · rintro ⟨j, hj, rfl⟩
      omega
    · intro hk
      exact ⟨k-1, by omega, by omega⟩
  change (∑ k ∈ Icc 1 N, (g k)⁻¹) ≤ g N
  rw [← heq, sum_image (fun i _ j _ hij ↦ by omega)]
  refine (sum_le_sum (fun k _ ↦ hstep k)).trans_eq ?_
  rw [sum_range_sub]
  simp [g]

private theorem negative_short_le {a : Finset ℕ} {S R : ℕ}
    (ha : a ⊆ Icc 1 S) (heven : ∀ k ∈ a, Even k) :
    ∑ k ∈ a, negativeWeight R k ≤ Real.sqrt S := by
  let N := S/2
  have hSN : 2*N ≤ S := by dsimp [N]; omega
  have hsub : a ⊆ Icc 1 (2*N) := by
    intro k hk
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp (ha hk)
    obtain ⟨j, hj⟩ := heven k hk
    exact mem_Icc.mpr ⟨h₁, by dsimp [N]; omega⟩
  calc
    _ ≤ ∑ k ∈ a, (Real.sqrt (k:ℝ))⁻¹ := by
      apply sum_le_sum
      intro k _
      unfold negativeWeight
      rw [← one_div]
      exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (Real.sqrt_nonneg _)
    _ ≤ ∑ k ∈ Icc 1 N, (Real.sqrt (2*(k:ℝ)))⁻¹ := by
      have h := sum_even_lags_le hsub heven
        (fun k ↦ (Real.sqrt (k : ℝ))⁻¹) (fun _ _ ↦ by positivity)
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
    _ ≤ Real.sqrt (2*N) := sum_inv_even_root_le N
    _ ≤ Real.sqrt S := Real.sqrt_le_sqrt (by exact_mod_cast hSN)

/-- Negative triangular lag bound from an interval count on the large lags
and parity on the small lags. -/
theorem negative_weighted_count_le {a : Finset ℕ} {S R : ℕ}
    (hS : 0 < S) (hSR : S ≤ R) (ha : a ⊆ Icc 1 R) (heven : ∀ k ∈ a, Even k)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hcount : ∀ i j, S+1 ≤ i → i ≤ j → j ≤ R →
      ((a ∩ Icc i j).card : ℝ) ≤ α * (Icc i j).card + β) :
    ∑ k ∈ a, negativeWeight R k ≤
      Real.sqrt S + α * ((4/3) * Real.sqrt R) + β / Real.sqrt S := by
  let short := a.filter (· ≤ S)
  let long := a.filter (S < ·)
  have rh : 0 < R := hS.trans_le hSR
  have sr : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have rr : (0 : ℝ) < R := Nat.cast_pos.mpr rh
  have hs : short ⊆ Icc 1 S := fun k hk ↦
    mem_Icc.mpr ⟨(mem_Icc.mp (ha (mem_filter.mp hk).1)).1, (mem_filter.mp hk).2⟩
  have hl : long ⊆ Icc (S+1) R := fun k hk ↦
    mem_Icc.mpr ⟨(mem_filter.mp hk).2, (mem_Icc.mp (ha (mem_filter.mp hk).1)).2⟩
  have near := negative_short_le (R := R) hs (fun k hk ↦ heven k (mem_filter.mp hk).1)
  have far := weighted_count_interval_le long (fun k ↦ negativeWeight R k) hl hβ
    (show 0 ≤ (Real.sqrt (S:ℝ))⁻¹ by positivity)
    (fun k hk ↦ by
      have hkR : (k : ℝ) ≤ R := Nat.cast_le.mpr (mem_Icc.mp hk).2
      have hkS : (S : ℝ) ≤ k := Nat.cast_le.mpr (le_trans (Nat.le_succ _) (mem_Icc.mp hk).1)
      refine ⟨negative_nonnegative rr hkR, ?_⟩
      unfold negativeWeight
      rw [← one_div]
      exact div_le_div₀ zero_le_one (sub_le_self _ (by positivity)) (Real.sqrt_pos.mpr sr)
        (Real.sqrt_le_sqrt hkS))
    (fun {i j k} hi hk hij hjk ↦ by
      have hpos : (0 : ℝ) < i := Nat.cast_pos.mpr (hS.trans_le (le_trans (Nat.le_succ _) hi))
      have hjlt : (0 : ℝ) < j := hpos.trans_le (Nat.cast_le.mpr hij)
      have hkle : (k : ℝ) ≤ R := Nat.cast_le.mpr hk
      have anti := negative_antitone rr
        (show (j : ℝ) ∈ Set.Ioc (0:ℝ) R from ⟨hjlt, (Nat.cast_le.mpr hjk).trans hkle⟩)
        (show (k : ℝ) ∈ Set.Ioc (0:ℝ) R from ⟨hjlt.trans_le (Nat.cast_le.mpr hjk), hkle⟩)
        (Nat.cast_le.mpr hjk)
      exact (min_le_right _ _).trans anti)
    (fun i j hi hij hj ↦ by
      exact (Nat.cast_le.mpr (card_le_card (inter_subset_inter (filter_subset _ _) Subset.rfl))).trans
        (hcount i j hi hij hj))
  have far_bound : ∑ k ∈ long, negativeWeight R k ≤
      α * ((4/3) * Real.sqrt R) + β * (Real.sqrt (S:ℝ))⁻¹ :=
    far.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (sum_negative_weight_le hSR rh) hα) _)
  have split : (∑ k ∈ short, negativeWeight R k) + (∑ k ∈ long, negativeWeight R k) =
      ∑ k ∈ a, negativeWeight R k := by
    simpa [short, long, not_le] using
      sum_filter_add_sum_filter_not a (fun k ↦ k ≤ S) (fun k : ℕ ↦ negativeWeight R k)
  rw [← split]
  simpa only [div_eq_mul_inv, add_assoc] using (add_le_add near far_bound)

/-- The positive lag sum over even integers has half the unrestricted mass
when the right endpoint is even. -/
theorem positive_even_lags_le {a : Finset ℕ} {N : ℕ} (hN : 0 < N)
    (ha : a ⊆ Icc 1 (2*N)) (heven : ∀ k ∈ a, Even k) :
    ∑ k ∈ a, positiveWeight (2*N) k ≤ (2/15) * (2*N) := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hr : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have h := sum_even_lags_le ha heven (fun k ↦ positiveWeight (2*N) k) (fun k hk ↦
    positive_nonnegative hr (by exact_mod_cast (mem_Icc.mp hk).2))
  have ratio (k : ℕ) : (↑(2*k : ℕ):ℝ) / (2*(N:ℝ)) = (k:ℝ)/N := by
    push_cast
    field_simp [hn.ne']
  have scale (k : ℕ) : positiveWeight (2*(N:ℝ)) (2*k : ℕ) = positiveWeight N k := by
    simp only [positiveWeight, ratio]
  simp only [scale] at h
  have hm := positive_sum_closed_le hN
  have cmp := h.trans hm
  push_cast
  linarith only [cmp]

/-- The negative lag sum over even integers likewise has half the
unrestricted mass. -/
theorem negative_even_lags_le {a : Finset ℕ} {N : ℕ} (hN : 0 < N)
    (ha : a ⊆ Icc 1 (2*N)) (heven : ∀ k ∈ a, Even k) :
    ∑ k ∈ a, negativeWeight (2*N) k ≤ (2/3) * Real.sqrt (2*N) := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hr : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have h := sum_even_lags_le ha heven (fun k ↦ negativeWeight (2*N) k) (fun k hk ↦
    negative_nonnegative hr (by exact_mod_cast (mem_Icc.mp hk).2))
  have scale (k : ℕ) :
      negativeWeight (2*N) (2*k : ℕ) = (Real.sqrt 2)⁻¹ * negativeWeight N k := by
    unfold negativeWeight
    push_cast
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    rw [show (2*(k:ℝ))/(2*N) = (k:ℝ)/N by
      field_simp [(Nat.cast_pos.mpr hN : (0 : ℝ) < N).ne']]
    ring
  simp only [scale, ← mul_sum] at h
  have hb := mul_le_mul_of_nonneg_left
    (sum_negative_weight_le (S := 0) (Nat.zero_le N) hN)
    (show 0 ≤ (Real.sqrt 2)⁻¹ by positivity)
  refine h.trans (hb.trans_eq ?_)
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have hsq : Real.sqrt 2 ^ 2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  field_simp [hp.ne']
  nlinarith only [hsq]

end

end OppermannP2.BrunLag
