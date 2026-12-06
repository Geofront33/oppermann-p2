import Batteries.Tactic.OpenPrivate
import LegendreP2.Bilinear

/-! The all-frequency form of A4 for the triangular-window tail. The
reciprocal phase term retains its own scale instead of being charged to
the largest rectangle scale. -/

namespace OppermannP2.TentTailBilinear

open Finset Real LegendreP2.Bilinear
open private choose_lag from LegendreP2.Bilinear

noncomputable section

/-- Scale the three terms in A4 without a frequency cutoff. Here `u` is
the frequency divided by the nominal rectangle cutoff, and `B₃` is the
scale of the reciprocal phase term. -/
theorem scaled_costs {T P R U v D X e B B₃ k u : ℝ}
    (hT : 0 < T) (hP : 0 < P) (hR : 0 < R) (hU : 0 < U) (hv : 0 < v)
    (he : 0 < e) (hB : 0 < B) (hB₃ : 0 ≤ B₃) (hk : 0 < k) (hu : 0 ≤ u)
    (volume : D = T * P) (lagRoot : v^2 = R)
    (phaseUpper : U^2 * B * P ≤ 2 * X * u)
    (phaseLower : k * X ≤ 2 * e * D * P * U^2)
    (lagLower : D^2 ≤ 2 * B^2 * R) (lagUpper : R * B^2 ≤ D^2)
    (positiveScale : X * D^4 * P ≤ B^7)
    (reciprocalScale : e * D^3 * P ≤ X * B₃^2) :
    (2 / R + 86 * U * v / T + 256 / (U * v)) * D^2 ≤
      4 * B^2 + 122 * B^2 * sqrt u + 512 * B * B₃ / sqrt k := by
  have hD : 0 < D := volume ▸ mul_pos hT hP
  have diagonal : 2 / R * D^2 ≤ 4 * B^2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hR]
    linarith only [lagLower]
  have positiveSquare : (U * v * D * P)^2 ≤ 2 * (B^2)^2 * u := by
    apply le_of_mul_le_mul_right (a := B^3) _ (by positivity)
    calc
      _ = (U^2 * B * P) * (R * B^2) * (D^2 * P) := by rw [← lagRoot]; ring
      _ ≤ (2 * X * u) * D^2 * (D^2 * P) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul phaseUpper lagUpper (by positivity)
            ((show 0 ≤ U^2 * B * P by positivity).trans phaseUpper)) (by positivity)
      _ = (X * D^4 * P) * (2 * u) := by ring
      _ ≤ B^7 * (2 * u) := mul_le_mul_of_nonneg_right positiveScale (by positivity)
      _ = _ := by ring
  have positiveRoot : 86 * (U * v * D * P) ≤ 122 * B^2 * sqrt u := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    calc
      _ = (86:ℝ)^2 * (U * v * D * P)^2 := by ring
      _ ≤ (86:ℝ)^2 * (2 * (B^2)^2 * u) :=
        mul_le_mul_of_nonneg_left positiveSquare (by norm_num)
      _ ≤ (122:ℝ)^2 * ((B^2)^2 * u) := by
        rw [show (86:ℝ)^2 * (2 * (B^2)^2 * u) = (86^2 * 2 : ℝ) * ((B^2)^2 * u) by ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by rw [mul_pow, sq_sqrt hu]; ring
  have positive : (86 * U * v / T) * D^2 ≤ 122 * B^2 * sqrt u := by
    have factor : 86 * U * v / T * D^2 = 86 * (U * v * D * P) := by
      rw [volume]
      field_simp
    simpa only [factor] using positiveRoot
  have reciprocalPhase : D^2 * k ≤ 2 * U^2 * B₃^2 := by
    apply le_of_mul_le_mul_left (a := e * D * P) _ (by positivity)
    calc
      _ = (e * D^3 * P) * k := by ring
      _ ≤ (X * B₃^2) * k := mul_le_mul_of_nonneg_right reciprocalScale hk.le
      _ = (k * X) * B₃^2 := by ring
      _ ≤ (2 * e * D * P * U^2) * B₃^2 :=
        mul_le_mul_of_nonneg_right phaseLower (sq_nonneg B₃)
      _ = _ := by ring
  have reciprocalRoot : D^2 * sqrt k ≤ 2 * (U * v) * B * B₃ := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    calc
      _ = (D^2 * k) * D^2 := by rw [mul_pow, sq_sqrt hk.le]; ring
      _ ≤ (2 * U^2 * B₃^2) * (2 * B^2 * R) :=
        mul_le_mul reciprocalPhase lagLower (sq_nonneg D) (by positivity)
      _ = _ := by rw [← lagRoot]; ring
  have reciprocal : 256 / (U * v) * D^2 ≤ 512 * B * B₃ / sqrt k := by
    rw [div_mul_eq_mul_div]
    apply (div_le_div_iff₀ (mul_pos hU hv) (sqrt_pos.mpr hk)).mpr
    calc
      _ = 256 * (D^2 * sqrt k) := by ring
      _ ≤ 256 * (2 * (U * v) * B * B₃) :=
        mul_le_mul_of_nonneg_left reciprocalRoot (by norm_num)
      _ = _ := by ring
  rw [add_mul, add_mul]
  exact add_le_add (add_le_add diagonal positive) reciprocal

/-- The three frequency terms after taking the square root. The
fourth roots are written as two square roots so the statement can be
used directly with the triangular Fourier moments. -/
theorem root_bound {N B B₃ k u : ℝ} (hB : 0 ≤ B) (hB₃ : 0 ≤ B₃)
    (hk : 0 < k)
    (bound : N^2 ≤ 4 * B^2 + 122 * B^2 * sqrt u + 512 * B * B₃ / sqrt k) :
    N ≤ 2 * B + 12 * B * sqrt (sqrt u) + 23 * sqrt (B * B₃) / sqrt (sqrt k) := by
  let a := 2 * B
  let b := 12 * B * sqrt (sqrt u)
  let c := 23 * sqrt (B * B₃) / sqrt (sqrt k)
  change N ≤ a + b + c
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have diagonal : 4 * B^2 = a^2 := by dsimp [a]; ring
  have positive : 122 * B^2 * sqrt u ≤ b^2 := by
    dsimp [b]
    rw [mul_pow, sq_sqrt (sqrt_nonneg _)]
    nlinarith only [mul_nonneg (sq_nonneg B) (sqrt_nonneg u)]
  have reciprocal : 512 * B * B₃ / sqrt k ≤ c^2 := by
    dsimp [c]
    rw [div_pow, mul_pow, sq_sqrt (mul_nonneg hB hB₃), sq_sqrt (sqrt_nonneg _)]
    apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
    nlinarith only [mul_nonneg hB hB₃]
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (add_nonneg (add_nonneg ha hb) hc)
  refine bound.trans ((add_le_add (add_le_add diagonal.le positive) reciprocal).trans ?_)
  nlinarith only [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc]

/-- All positive integer frequencies in the reciprocal bilinear sum.
The lag range follows from the diagonal scale, and the reciprocal term
is priced using `B₃` even when the overall budget is larger. -/
theorem rectangle_all_frequencies {T P k : ℕ} {x X e B B₃ : ℝ}
    (hT : 0 < T) (hP : 0 < P) (hk : 0 < k)
    (he : 1 ≤ e) (hX : 0 < X) (hB : 0 < B) (hB₃ : 0 ≤ B₃)
    (hxlo : X / 2 ≤ x) (hxhi : x ≤ 2 * X)
    (large : B < (T:ℝ) * P) (balance : (T:ℝ) * P * T ≤ B^2)
    (positiveScale : X * ((T:ℝ) * P)^4 * P ≤ B^7)
    (reciprocalScale : e * ((T:ℝ) * P)^3 * P ≤ X * B₃^2)
    (a b : ℕ → ℂ) (ha : ∀ m ∈ Ico T (2*T), ‖a m‖ ≤ 1)
    (hb : ∀ l ∈ Ico P (2*P), ‖b l‖ ≤ 1) :
    ‖∑ m ∈ Ico T (2*T), a m * ∑ l ∈ Ico P (2*P), shortRow (k*x/e) b m l‖ ≤
      2 * B + 12 * B * sqrt (sqrt ((k:ℝ) * B / ((T:ℝ) * P))) +
        23 * sqrt (B * B₃) / sqrt (sqrt (k:ℝ)) := by
  obtain ⟨R, hR, hRP, lagLower, lagUpper⟩ := choose_lag hT hP hB large balance
  let D : ℝ := T * P
  let u : ℝ := (k:ℝ) * B / D
  let t : ℝ := (k:ℝ) * x / e
  let U := sqrt (t / (D * P))
  have hTr : 0 < (T:ℝ) := by exact_mod_cast hT
  have hPr : 0 < (P:ℝ) := by exact_mod_cast hP
  have hkr : 0 < (k:ℝ) := by exact_mod_cast hk
  have hRr : 0 < (R:ℝ) := by exact_mod_cast hR
  have hed : 0 < e := lt_of_lt_of_le zero_lt_one he
  have hD : 0 < D := by dsimp [D]; positivity
  have hx : 0 < x := by linarith only [hX, hxlo]
  have ht : 0 < t := by dsimp [t]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hU : 0 < U := by dsimp [U]; positivity
  have rootSq : U^2 = t / (D * P) := sq_sqrt (by positivity)
  have phase : t = U^2 * T * (P:ℝ)^2 := by
    rw [rootSq]
    dsimp [D]
    field_simp
  have phaseUpper : U^2 * B * P ≤ 2 * X * u := by
    calc
      _ = (x / e) * u := by
        rw [rootSq]
        dsimp [t, u]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_self hx.le he).trans hxhi) hu
  have phaseLower : (k:ℝ) * X ≤ 2 * e * D * P * U^2 := by
    calc
      _ ≤ (k:ℝ) * (2 * x) :=
        mul_le_mul_of_nonneg_left (by linarith only [hxlo]) hkr.le
      _ = _ := by rw [rootSq]; dsimp [t]; field_simp
  have raw := exponential_rectangle hT hR hRP hU phase a b ha hb
  have costs := scaled_costs hTr hPr hRr hU (sqrt_pos.mpr hRr) hed hB hB₃ hkr hu
    (D := D) rfl (sq_sqrt hRr.le) phaseUpper phaseLower lagLower lagUpper
    positiveScale reciprocalScale
  apply root_bound hB.le hB₃ hkr
  exact ((div_le_iff₀ (sq_pos_of_pos hD)).mp raw).trans costs

end

end OppermannP2.TentTailBilinear
