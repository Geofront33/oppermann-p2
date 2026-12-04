/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under the Apache 2.0 license included in this directory.
Authors: Jason Hickey, Claude
Adaptation: extracts only the finite sawtooth approximation and its prerequisites
from Salt, commit 4fe793a542a0955b9bbd1794104bc39089c823a8.
Upstream files: Salt/LS/Defs.lean, Salt/LS/Dist.lean, Salt/MR/Sawtooth.lean,
and Salt/Weil/Sawtooth.lean. The surrounding analytic number theory is omitted.
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Tactic

@[expose] public section

namespace Salt.LS

/-- The mod-1 circle distance: the distance from `x - y` to the nearest
integer. -/
noncomputable def dist₁ (x y : ℝ) : ℝ := |x - y - round (x - y)|

/-- `dist₁ x x = 0`. -/
@[simp]
theorem dist₁_self (x : ℝ) : dist₁ x x = 0 := by simp [dist₁]

/-- `0 ≤ dist₁ x y`. -/
theorem dist₁_nonneg (x y : ℝ) : 0 ≤ dist₁ x y := abs_nonneg _

/-- `dist₁ x y ≤ 1 / 2`: the distance to the nearest integer is at most a half
(mathlib's `abs_sub_round`). -/
theorem dist₁_le_half (x y : ℝ) : dist₁ x y ≤ 1 / 2 := abs_sub_round (x - y)

/-- `dist₁ x y ≤ |x - y|`: the circle distance is at most the real distance. -/
theorem dist₁_le_abs (x y : ℝ) : dist₁ x y ≤ |x - y| := by
  unfold dist₁
  simpa using round_le (x - y) 0

/-- `dist₁ x y = dist₁ y x`. -/
theorem dist₁_comm (x y : ℝ) : dist₁ x y = dist₁ y x := by
  have h1 : dist₁ x y ≤ dist₁ y x := by
    have := round_le (x - y) (-round (y - x))
    have he : x - y - ((-round (y - x) : ℤ) : ℝ) = -(y - x - round (y - x)) := by
      push_cast; ring
    rw [he, abs_neg] at this
    exact this
  have h2 : dist₁ y x ≤ dist₁ x y := by
    have := round_le (y - x) (-round (x - y))
    have he : y - x - ((-round (x - y) : ℤ) : ℝ) = -(x - y - round (x - y)) := by
      push_cast; ring
    rw [he, abs_neg] at this
    exact this
  exact le_antisymm h1 h2

/-- `dist₁ (x + n) y = dist₁ x y` for every integer `n`. -/
theorem dist₁_add_int_left (x y : ℝ) (n : ℤ) : dist₁ (x + n) y = dist₁ x y := by
  unfold dist₁
  have hxy : x + (n : ℝ) - y = (x - y) + (n : ℝ) := by ring
  rw [hxy, round_add_intCast]
  congr 1
  push_cast
  ring

/-- `dist₁ x (y + n) = dist₁ x y` for every integer `n`. -/
theorem dist₁_add_int_right (x y : ℝ) (n : ℤ) : dist₁ x (y + n) = dist₁ x y := by
  rw [dist₁_comm x (y + n), dist₁_add_int_left y x n, dist₁_comm]

/-- The triangle inequality `dist₁ x z ≤ dist₁ x y + dist₁ y z`. -/
theorem dist₁_triangle (x y z : ℝ) : dist₁ x z ≤ dist₁ x y + dist₁ y z := by
  unfold dist₁
  have h1 : |x - z - round (x - z)|
      ≤ |x - z - ((round (x - y) + round (y - z) : ℤ) : ℝ)| :=
    round_le (x - z) (round (x - y) + round (y - z))
  have h2 : x - z - ((round (x - y) + round (y - z) : ℤ) : ℝ)
      = (x - y - round (x - y)) + (y - z - round (y - z)) := by push_cast; ring
  calc |x - z - round (x - z)|
      ≤ |x - z - ((round (x - y) + round (y - z) : ℤ) : ℝ)| := h1
    _ = |(x - y - round (x - y)) + (y - z - round (y - z))| := by rw [h2]
    _ ≤ |x - y - round (x - y)| + |y - z - round (y - z)| := abs_add_le _ _

/-- `dist₁ x y = 0 ↔ ∃ n : ℤ, x - y = n`: the circle distance vanishes exactly when
`x - y` is an integer. -/
theorem dist₁_eq_zero_iff (x y : ℝ) : dist₁ x y = 0 ↔ ∃ n : ℤ, x - y = n := by
  unfold dist₁
  rw [abs_eq_zero, sub_eq_zero]
  constructor
  · intro h
    exact ⟨round (x - y), h⟩
  · rintro ⟨n, hn⟩
    rw [hn, round_intCast]

end Salt.LS
namespace Salt.LS
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)
end Salt.LS
namespace Salt.MR

open Complex Filter Topology Finset

open scoped Real

/-! ## §1 — Abel's inequality -/

section AbelInequality

variable {u b : ℕ → ℝ} {B : ℝ}

/-- **Abel's inequality.**  If the partial sums of `u` are bounded by `B` and `b` is a
nonnegative antitone sequence, then `|∑_{n < M} u n * b n| ≤ B * b 0`. -/
theorem abs_sum_mul_le_of_bounded (hS : ∀ N, |∑ n ∈ range N, u n| ≤ B)
    (hb0 : ∀ n, 0 ≤ b n) (hbanti : Antitone b) (M : ℕ) :
    |∑ n ∈ range M, u n * b n| ≤ B * b 0 := by
  have hB : (0 : ℝ) ≤ B := by simpa using hS 0
  have key : ∑ n ∈ range M, u n * b n =
      b (M - 1) * (∑ i ∈ range M, u i)
        - ∑ i ∈ range (M - 1), (b (i + 1) - b i) * ∑ j ∈ range (i + 1), u j := by
    have h := Finset.sum_range_by_parts b u M
    simp only [smul_eq_mul] at h
    rw [← h]
    exact Finset.sum_congr rfl fun n _ => mul_comm _ _
  have h1 : |b (M - 1) * ∑ i ∈ range M, u i| ≤ B * b (M - 1) := by
    rw [abs_mul, abs_of_nonneg (hb0 _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hS M) (hb0 _)
  have h2 : |∑ i ∈ range (M - 1), (b (i + 1) - b i) * ∑ j ∈ range (i + 1), u j|
      ≤ B * (b 0 - b (M - 1)) := by
    calc |∑ i ∈ range (M - 1), (b (i + 1) - b i) * ∑ j ∈ range (i + 1), u j|
        ≤ ∑ i ∈ range (M - 1), |(b (i + 1) - b i) * ∑ j ∈ range (i + 1), u j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range (M - 1), (b i - b (i + 1)) * B := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr (hbanti (Nat.le_succ i))), neg_sub]
          exact mul_le_mul_of_nonneg_left (hS _) (by linarith [hbanti (Nat.le_succ i)])
      _ = (b 0 - b (M - 1)) * B := by rw [← Finset.sum_mul, Finset.sum_range_sub' b (M - 1)]
      _ = B * (b 0 - b (M - 1)) := mul_comm _ _
  rw [key]
  calc |b (M - 1) * (∑ i ∈ range M, u i)
        - ∑ i ∈ range (M - 1), (b (i + 1) - b i) * ∑ j ∈ range (i + 1), u j|
      ≤ |b (M - 1) * ∑ i ∈ range M, u i|
        + |∑ i ∈ range (M - 1), (b (i + 1) - b i) * ∑ j ∈ range (i + 1), u j| := abs_sub _ _
    _ ≤ B * b (M - 1) + B * (b 0 - b (M - 1)) := add_le_add h1 h2
    _ = B * b 0 := by ring

/-- The tail form of Abel's inequality: the block of the series starting at `N` is bounded by
`2 B b N`. -/
theorem abs_sum_shift_mul_le_of_bounded (hS : ∀ N, |∑ n ∈ range N, u n| ≤ B)
    (hb0 : ∀ n, 0 ≤ b n) (hbanti : Antitone b) (N M : ℕ) :
    |∑ n ∈ range M, u (n + N) * b (n + N)| ≤ 2 * B * b N := by
  have hS' : ∀ K, |∑ n ∈ range K, u (n + N)| ≤ 2 * B := by
    intro K
    have e1 : ∑ n ∈ Finset.Ico N (N + K), u n = ∑ n ∈ range K, u (n + N) := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp [add_comm]
    have e2 : ∑ n ∈ range N, u n + ∑ n ∈ Finset.Ico N (N + K), u n = ∑ n ∈ range (N + K), u n :=
      Finset.sum_range_add_sum_Ico _ (Nat.le_add_right N K)
    have e3 : ∑ n ∈ range K, u (n + N) = (∑ n ∈ range (N + K), u n) - ∑ n ∈ range N, u n := by
      rw [← e1, ← e2]; ring
    rw [e3]
    calc |(∑ n ∈ range (N + K), u n) - ∑ n ∈ range N, u n|
        ≤ |∑ n ∈ range (N + K), u n| + |∑ n ∈ range N, u n| := abs_sub _ _
      _ ≤ B + B := add_le_add (hS _) (hS _)
      _ = 2 * B := by ring
  have h := abs_sum_mul_le_of_bounded (u := fun n => u (n + N)) (b := fun n => b (n + N)) hS'
    (fun n => hb0 _) (fun i j hij => hbanti (by omega)) M
  simpa using h

end AbelInequality
/-! ## §3 — the geometry of `1 − e^{2πix}` -/

section Geometry

variable {x : ℝ}

/-- The `n`-th power of `e^{2πix}` has imaginary part `sin (2πnx)`. -/
theorem exp_pow_im (x : ℝ) (n : ℕ) :
    ((Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * I)) ^ n).im = Real.sin (2 * Real.pi * x * n) := by
  rw [← Complex.exp_nat_mul,
    show ((n : ℂ) * (((2 * Real.pi * x : ℝ) : ℂ) * I))
      = (((2 * Real.pi * x * n : ℝ) : ℂ)) * I by push_cast; ring]
  exact Complex.exp_ofReal_mul_I_im _

/-- `sin (πx) > 0` on `(0,1)`. -/
theorem sin_pi_mul_pos (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 0 < Real.sin (Real.pi * x) := by
  obtain ⟨hx0, hx1⟩ := hx
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  nlinarith only [hx1, Real.pi_pos]

/-- The half-angle identity `1 − cos (2πx) = 2 sin²(πx)`. -/
theorem one_sub_cos_two_pi_mul (x : ℝ) :
    1 - Real.cos (2 * Real.pi * x) = 2 * Real.sin (Real.pi * x) ^ 2 := by
  rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.cos_two_mul']
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi * x)]

/-- **The polar form of `1 − e^{2πix}`** for `x ∈ (0,1)`: modulus `2 sin (πx) > 0`, argument
`πx − π/2 ∈ (−π/2, π/2)`. -/
theorem one_sub_exp_eq (x : ℝ) :
    1 - Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * I)
      = ((2 * Real.sin (Real.pi * x) : ℝ) : ℂ)
        * (Complex.cos ((Real.pi * x - Real.pi / 2 : ℝ) : ℂ)
          + Complex.sin ((Real.pi * x - Real.pi / 2 : ℝ) : ℂ) * I) := by
  have h1 : Real.cos (2 * Real.pi * x) = 1 - 2 * Real.sin (Real.pi * x) ^ 2 := by
    linarith [one_sub_cos_two_pi_mul x]
  have h2 : Real.sin (2 * Real.pi * x) = 2 * Real.sin (Real.pi * x) * Real.cos (Real.pi * x) := by
    rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.sin_two_mul]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, h1, h2]
  push_cast
  ring

/-- `‖1 − e^{2πix}‖ = 2 sin(πx)` for `x ∈ (0,1)` (`hx`): the polar form `one_sub_exp_eq`, the
unit modulus of `cos θ + i sin θ`, and `sin_pi_mul_pos` for the sign of the modulus. Consumed
here by `exp_ne_one`, `abs_sum_sin_le`, `abs_sum_cos_le` and the sawtooth value (§4), and across
`Salt/` by `EvenChiFourier` and `EvenChiSine` (the modulus of `1 − ζ^a` at `a/q ∈ (0,1)`). -/
theorem norm_one_sub_exp (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ‖1 - Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * I)‖ = 2 * Real.sin (Real.pi * x) := by
  rw [one_sub_exp_eq x, norm_mul, Complex.norm_cos_add_sin_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by linarith [sin_pi_mul_pos hx])]

/-- `e^{2πix} ≠ 1` for `x ∈ (0,1)` (`hx`): were it `1`, `norm_one_sub_exp` would read
`0 = 2 sin(πx)` against `sin_pi_mul_pos`. The `z ≠ 1` the geometric sums of `abs_sum_sin_le` and
`abs_sum_cos_le` divide by; in-file consumers only. -/
theorem exp_ne_one (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * I) ≠ 1 := by
  intro h
  have hn := norm_one_sub_exp hx
  rw [h, sub_self, norm_zero] at hn
  linarith [sin_pi_mul_pos hx]

/-- **The partial sums of `sin (2πnx)` are bounded**, uniformly in `N`. -/
theorem abs_sum_sin_le (hx : x ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) :
    |∑ n ∈ range N, Real.sin (2 * Real.pi * x * n)| ≤ 1 / Real.sin (Real.pi * x) := by
  set z : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * I) with hz
  have hzne : z ≠ 1 := exp_ne_one hx
  have hnz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hsin : 0 < Real.sin (Real.pi * x) := sin_pi_mul_pos hx
  have heq : ∑ n ∈ range N, Real.sin (2 * Real.pi * x * n) = (∑ n ∈ range N, z ^ n).im := by
    rw [Complex.im_sum]
    exact Finset.sum_congr rfl fun n _ => (exp_pow_im x n).symm
  rw [heq]
  refine le_trans (Complex.abs_im_le_norm _) ?_
  rw [geom_sum_eq hzne, norm_div]
  have hnum : ‖z ^ N - 1‖ ≤ 2 := by
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_pow, hnz, one_pow, norm_one]
    norm_num
  have hden : ‖z - 1‖ = 2 * Real.sin (Real.pi * x) := by
    rw [← norm_neg, neg_sub]
    exact norm_one_sub_exp hx
  rw [hden, div_le_div_iff₀ (by linarith) hsin]
  nlinarith only [hsin, hnum]
end Geometry

/-! ## §4 — the sawtooth Fourier series -/

/-- **The sawtooth Fourier series** `∑_{n ≥ 1} sin (2πnx) / n = π (1/2 − x)` on `(0,1)`, stated as
a limit of partial sums: the series is only conditionally convergent, so this is deliberately NOT
a `tsum` statement. -/
theorem tendsto_sum_sin_div_nat {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun N => ∑ n ∈ range N, Real.sin (2 * Real.pi * x * n) / n) atTop
      (𝓝 (Real.pi * (1 / 2 - x))) := by
  set c : ℕ → ℝ := fun n => Real.sin (2 * Real.pi * x * n) with hc
  set f : ℕ → ℝ := fun n => c n / n with hf
  set z : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * I) with hz
  have hsin : 0 < Real.sin (Real.pi * x) := sin_pi_mul_pos hx
  have hnz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  -- Step 1: convergence, by Dirichlet's test.
  have hbdd : ∀ n : ℕ, ‖∑ i ∈ range n, c (i + 1)‖ ≤ 1 / Real.sin (Real.pi * x) := by
    intro n
    have h : ∑ i ∈ range n, c (i + 1) = ∑ i ∈ range (n + 1), c i := by
      rw [Finset.sum_range_succ' c n]
      simp [hc]
    rw [Real.norm_eq_abs, h]
    exact abs_sum_sin_le hx (n + 1)
  have hanti : Antitone (fun i : ℕ => 1 / ((i : ℝ) + 1)) := by
    intro i j hij
    have hij' : ((i : ℝ) + 1) ≤ ((j : ℝ) + 1) := by
      have : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      linarith
    simp only [one_div]
    exact inv_anti₀ (by positivity) hij'
  have hzero : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hcauchy := hanti.cauchySeq_series_mul_of_tendsto_zero_of_bounded hzero hbdd
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete hcauchy
  simp only [smul_eq_mul] at hT
  have hTf : Tendsto (fun N => ∑ n ∈ range N, f n) atTop (𝓝 T) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    refine hT.congr fun N => ?_
    rw [Finset.sum_range_succ' f N]
    have h0 : f 0 = 0 := by simp [hf, hc]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hf]
    push_cast
    ring
  -- Step 2: Abel's limit theorem transfers the value from the power series.
  have habel := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hTf
  have hval : ∀ r : ℝ, |r| < 1 →
      ∑' n : ℕ, f n * r ^ n = -(Complex.log (1 - (r : ℂ) * z)).im := by
    intro r hr
    have hnorm : ‖(r : ℂ) * z‖ < 1 := by
      rw [norm_mul, hnz, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hr
    have H2 := Complex.hasSum_im (Complex.hasSum_taylorSeries_neg_log hnorm)
    have hcongr : ∀ n : ℕ, (((r : ℂ) * z) ^ n / (n : ℂ)).im = f n * r ^ n := by
      intro n
      have e : ((r : ℂ) * z) ^ n / (n : ℂ) = (((r ^ n / n : ℝ)) : ℂ) * z ^ n := by
        push_cast
        ring
      rw [e, Complex.im_ofReal_mul, exp_pow_im x n]
      simp only [hf, hc]
      ring
    have H3 : HasSum (fun n : ℕ => f n * r ^ n) (-(Complex.log (1 - (r : ℂ) * z))).im :=
      H2.congr_fun fun n => (hcongr n).symm
    rw [H3.tsum_eq, Complex.neg_im]
  have heventually : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
      ∑' n : ℕ, f n * r ^ n = -(Complex.log (1 - (r : ℂ) * z)).im := by
    have h1 : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), r < 1 := self_mem_nhdsWithin
    have h2 : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), -1 < r :=
      nhdsWithin_le_nhds (eventually_gt_nhds (by norm_num))
    filter_upwards [h1, h2] with r hr1 hr2
    exact hval r (abs_lt.mpr ⟨hr2, hr1⟩)
  have habel' : Tendsto (fun r : ℝ => -(Complex.log (1 - (r : ℂ) * z)).im) (𝓝[<] (1 : ℝ)) (𝓝 T) :=
    habel.congr' heventually
  -- Step 3: the limit of the right-hand side, by continuity of `log` at `1 − z`.
  have hpolar : 1 - z = ((2 * Real.sin (Real.pi * x) : ℝ) : ℂ)
      * (Complex.cos ((Real.pi * x - Real.pi / 2 : ℝ) : ℂ)
        + Complex.sin ((Real.pi * x - Real.pi / 2 : ℝ) : ℂ) * I) := one_sub_exp_eq x
  have hre : (1 - z).re = 1 - Real.cos (2 * Real.pi * x) := by
    rw [hz, Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
  have hslit : (1 - z) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    rw [hre, one_sub_cos_two_pi_mul]
    positivity
  have hcont : Tendsto (fun r : ℝ => -(Complex.log (1 - (r : ℂ) * z)).im) (𝓝[<] (1 : ℝ))
      (𝓝 (-(Complex.log (1 - z)).im)) := by
    have h1 : ContinuousAt (fun r : ℝ => (1 : ℂ) - (r : ℂ) * z) 1 :=
      continuousAt_const.sub (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
    have h2 : ContinuousAt (fun r : ℝ => Complex.log (1 - (r : ℂ) * z)) 1 := by
      refine h1.clog ?_
      rw [Complex.ofReal_one, one_mul]
      exact hslit
    have h3 : ContinuousAt (fun r : ℝ => -(Complex.log (1 - (r : ℂ) * z)).im) 1 :=
      ContinuousAt.neg (ContinuousAt.comp (g := Complex.im)
        Complex.continuous_im.continuousAt h2)
    have h4 := (h3.continuousWithinAt (s := Set.Iio (1 : ℝ))).tendsto
    rw [Complex.ofReal_one, one_mul] at h4
    exact h4
  -- Step 4: the argument of `1 − z`.
  have harg : (Complex.log (1 - z)).im = Real.pi * x - Real.pi / 2 := by
    rw [Complex.log_im, hpolar]
    refine Complex.arg_mul_cos_add_sin_mul_I (by linarith) (Set.mem_Ioc.mpr ⟨?_, ?_⟩)
    · nlinarith only [Real.pi_pos, hx.1]
    · nlinarith only [Real.pi_pos, hx.2, hx.1]
  have hTval : T = Real.pi * (1 / 2 - x) := by
    have h := tendsto_nhds_unique habel' hcont
    rw [harg] at h
    linarith
  rw [← hTval]
  exact hTf
end Salt.MR
namespace Salt.Weil

open scoped BigOperators
open Salt.LS

/-! ### `e`- and `dist₁`-arithmetic (local re-derivations of the completion kernel's privates) -/

/-- `dist₁` only sees the difference: `dist₁ x y = dist₁ (x − y) 0`. -/
lemma dist₁_sub_zero (x y : ℝ) : dist₁ x y = dist₁ (x - y) 0 := by
  unfold dist₁; rw [sub_zero]

/-- `dist₁` is negation-symmetric at `0`: `dist₁ (−x) 0 = dist₁ x 0`. -/
lemma dist₁_neg_zero (x : ℝ) : dist₁ (-x) 0 = dist₁ x 0 := by
  have h : dist₁ (-x) 0 = dist₁ 0 x := by unfold dist₁; simp only [sub_zero, zero_sub]
  rw [h, dist₁_comm]

/-! ## S1 — (7.2), the sawtooth Fourier expansion

HB p.221: `ψ(θ) = −∑_{0<|m|≤K} e(mθ)/(2πim) + O(Min(1/(K‖θ‖), 1))`.  The `O(·)` is replaced
here by the explicit constant `5/2`.

**Corpus reuse (the VK-forgetting lesson, `flags.md:21016`).**  The analytic core is already in
the corpus and is *not* re-proved here:

* `Salt.MR.tendsto_sum_sin_div_nat` (`Salt/MR/Sawtooth.lean:365`) — the sawtooth Fourier series
  `∑_{n≥1} sin(2πnx)/n → π(1/2 − x)` on `(0,1)`, the conditionally convergent identity mathlib
  lacks (it was landed for the Hurwitz-zeta `k = 0` case of `LandauOdd`);
* `Salt.MR.abs_sum_sin_le` (`:329`) — `|∑_{n<N} sin(2πnx)| ≤ 1/sin(πx)`;
* `Salt.MR.abs_sum_shift_mul_le_of_bounded` (`:100`) — Abel's inequality in tail form.

What is new here is only the *rate*: the tail `∑_{n>K}` is Abel-summed against `1/n`, giving
`|R_K θ| ≤ (π(K+1)‖θ‖)⁻¹` off the integers, and a direct `|sin| ≤ 2π‖·‖` estimate gives the
uniform arm `|R_K θ| ≤ 1/2 + 2K‖θ‖`.
-/

/-- The sawtooth `ψ θ = θ − ⌊θ⌋ − 1/2` (`Int.fract θ − 1/2`). -/
noncomputable def sawtooth (θ : ℝ) : ℝ := Int.fract θ - 1 / 2

/-- The truncated Fourier sum of (7.2): `−∑_{0<|m|≤K} e(mθ)/(2πim)`. -/
noncomputable def sawtoothFourier (K : ℕ) (θ : ℝ) : ℂ :=
  -∑ m ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0,
      e ((m : ℝ) * θ) / (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ))

/-- The (7.2) remainder `R_K`, defined as the exact defect of the truncated series. -/
noncomputable def sawtoothRem (K : ℕ) (θ : ℝ) : ℂ := (sawtooth θ : ℂ) - sawtoothFourier K θ

/-- The (7.2) majorant `Min(1/(K‖θ‖), 1)`, in the §D5 **degenerate-split** form: on the
integers (`dist₁ θ 0 = 0`) the value is the honest `1`, never a junk `⊤` or `0`. -/
noncomputable def sawtoothMajorant (K : ℕ) (θ : ℝ) : ℝ :=
  if dist₁ θ 0 = 0 then 1 else min (((K : ℝ) * dist₁ θ 0)⁻¹) 1

/-- **(7.2), the identity half.**  N7 quotes this as (7.2): the sawtooth *equals* its truncated
Fourier sum plus `R_K`, with no hypotheses at all.  The size of `R_K` is
`norm_sawtoothRem_le`. -/
theorem sawtooth_fourier_expansion (K : ℕ) (θ : ℝ) :
    (sawtooth θ : ℂ) = sawtoothFourier K θ + sawtoothRem K θ := by
  unfold sawtoothRem; ring

/-! ### The complex truncation collapses to a real sine sum -/

/-- `e` in Cartesian form. -/
private lemma e_eq_cos_add_sin (x : ℝ) :
    e x = (Real.cos (2 * Real.pi * x) : ℂ) + (Real.sin (2 * Real.pi * x) : ℂ) * Complex.I := by
  unfold e
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))
        = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- The `±m` pair of (7.2) collapses to the real term `sin(2πmθ)/(πm)`. -/
private lemma e_pair (θ : ℝ) {m : ℤ} (hm : m ≠ 0) :
    e ((m : ℝ) * θ) / (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ))
      + e (((-m : ℤ) : ℝ) * θ) / (2 * (Real.pi : ℂ) * Complex.I * (((-m : ℤ)) : ℂ))
      = ((Real.sin (2 * Real.pi * θ * m) / (Real.pi * m) : ℝ) : ℂ) := by
  have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 : 2 * Real.pi * ((m : ℝ) * θ) = 2 * Real.pi * θ * (m : ℝ) := by ring
  have h2 : 2 * Real.pi * ((((-m : ℤ)) : ℝ) * θ) = -(2 * Real.pi * θ * (m : ℝ)) := by
    push_cast; ring
  rw [e_eq_cos_add_sin, e_eq_cos_add_sin, h1, h2, Real.cos_neg, Real.sin_neg]
  push_cast
  field_simp
  ring

/-- The `K = 0` .. `K` induction collapsing (7.2)'s two-sided sum to a one-sided sine sum. -/
lemma icc_erase_succ (K : ℕ) :
    (Finset.Icc (-((K : ℤ) + 1)) ((K : ℤ) + 1)).erase 0
      = insert ((K : ℤ) + 1)
          (insert (-((K : ℤ) + 1)) ((Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0)) := by
  ext m
  simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert]
  omega

/-- Pairing `±m` in the truncated Fourier sum: `∑_{0 < |m| ≤ K} e(mθ)/(2πim)` equals the real
sum `∑_{m ≤ K} sin(2πθm)/(πm)` cast to `ℂ` (the `m = 0` term of the range is `0`). -/
private lemma sum_pair_eq (K : ℕ) (θ : ℝ) :
    ∑ m ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0,
        e ((m : ℝ) * θ) / (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ))
      = ((∑ m ∈ Finset.range (K + 1),
            Real.sin (2 * Real.pi * θ * m) / (Real.pi * m) : ℝ) : ℂ) := by
  induction K with
  | zero => simp
  | succ K ih =>
      have hcast : ((K + 1 : ℕ) : ℤ) = (K : ℤ) + 1 := by push_cast; ring
      have hnm1 : ((K : ℤ) + 1) ∉
          insert (-((K : ℤ) + 1)) ((Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0) := by
        simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_Icc]
        omega
      have hnm2 : (-((K : ℤ) + 1)) ∉ (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0 := by
        simp only [Finset.mem_erase, Finset.mem_Icc]
        omega
      rw [hcast, icc_erase_succ K, Finset.sum_insert hnm1, Finset.sum_insert hnm2,
        Finset.sum_range_succ]
      have hpair := e_pair θ (m := (K : ℤ) + 1) (by omega)
      push_cast at hpair ⊢
      rw [ih] at *
      push_cast
      rw [← hpair]
      ring

/-- `sawtoothFourier K θ` is the real sum `−∑_{m ≤ K} sin(2πθm)/(πm)` cast to `ℂ`
(`sum_pair_eq`). -/
private lemma sawtoothFourier_eq (K : ℕ) (θ : ℝ) :
    sawtoothFourier K θ
      = ((-∑ m ∈ Finset.range (K + 1),
            Real.sin (2 * Real.pi * θ * m) / (Real.pi * m) : ℝ) : ℂ) := by
  unfold sawtoothFourier
  rw [sum_pair_eq]
  push_cast
  ring

/-- The real remainder behind `sawtoothRem`. -/
private noncomputable def remReal (K : ℕ) (θ : ℝ) : ℝ :=
  sawtooth θ + ∑ m ∈ Finset.range (K + 1), Real.sin (2 * Real.pi * θ * m) / (Real.pi * m)

/-- `‖sawtoothRem K θ‖ = |remReal K θ|`: the remainder is the real number `remReal K θ` cast to
`ℂ` (`sawtoothFourier_eq`). -/
private lemma norm_sawtoothRem_eq (K : ℕ) (θ : ℝ) : ‖sawtoothRem K θ‖ = |remReal K θ| := by
  unfold sawtoothRem remReal
  rw [sawtoothFourier_eq]
  rw [show ((sawtooth θ : ℝ) : ℂ)
        - ((-∑ m ∈ Finset.range (K + 1),
              Real.sin (2 * Real.pi * θ * m) / (Real.pi * m) : ℝ) : ℂ)
      = ((sawtooth θ + ∑ m ∈ Finset.range (K + 1),
              Real.sin (2 * Real.pi * θ * m) / (Real.pi * m) : ℝ) : ℂ) by push_cast; ring]
  rw [Complex.norm_real, Real.norm_eq_abs]

/-! ### The uniform arm: `|R_K θ| ≤ 1/2 + 2K‖θ‖` -/

/-- `|sin (2π y)| ≤ 2π·dist₁(y, 0)`: reduce `y` mod `1` and use `|sin t| ≤ |t|`. -/
private lemma abs_sin_le_two_pi_dist (y : ℝ) :
    |Real.sin (2 * Real.pi * y)| ≤ 2 * Real.pi * dist₁ y 0 := by
  have hred : Real.sin (2 * Real.pi * y)
      = Real.sin (2 * Real.pi * (y - (round y : ℝ))) := by
    rw [show 2 * Real.pi * (y - (round y : ℝ))
          = 2 * Real.pi * y + (-(round y) : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi]
  have hd : dist₁ y 0 = |y - (round y : ℝ)| := by unfold dist₁; simp only [sub_zero]
  rw [hred, hd]
  calc |Real.sin (2 * Real.pi * (y - (round y : ℝ)))| ≤ |2 * Real.pi * (y - (round y : ℝ))| :=
        Real.abs_sin_le_abs
    _ = 2 * Real.pi * |y - (round y : ℝ)| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

/-- Subadditivity of `dist₁` along `ℕ`-multiples: `‖nθ‖ ≤ n‖θ‖`. -/
private lemma dist₁_natMul_le (θ : ℝ) : ∀ i : ℕ,
    dist₁ (θ * ((i : ℝ) + 1)) 0 ≤ ((i : ℝ) + 1) * dist₁ θ 0 := by
  intro i
  induction i with
  | zero => simp
  | succ j ihj =>
      have hstep : dist₁ (θ * (((j : ℝ) + 1) + 1)) 0
          ≤ dist₁ (θ * (((j : ℝ) + 1) + 1)) (θ * ((j : ℝ) + 1)) + dist₁ (θ * ((j : ℝ) + 1)) 0 :=
        dist₁_triangle _ _ _
      have heq : dist₁ (θ * (((j : ℝ) + 1) + 1)) (θ * ((j : ℝ) + 1)) = dist₁ θ 0 := by
        rw [dist₁_sub_zero, show θ * (((j : ℝ) + 1) + 1) - θ * ((j : ℝ) + 1) = θ from by ring]
      rw [heq] at hstep
      have hd0 : (0 : ℝ) ≤ dist₁ θ 0 := dist₁_nonneg _ _
      push_cast
      linarith only [hstep, ihj]

/-- Each `m`-term of the truncation is `≤ 2‖θ‖` in modulus (`m ≥ 1`). -/
private lemma abs_term_le (θ : ℝ) (i : ℕ) :
    |Real.sin (2 * Real.pi * θ * ((i : ℝ) + 1)) / (Real.pi * ((i : ℝ) + 1))|
      ≤ 2 * dist₁ θ 0 := by
  have hpos : (0 : ℝ) < Real.pi * ((i : ℝ) + 1) := by positivity
  have hkey : |Real.sin (2 * Real.pi * (θ * ((i : ℝ) + 1)))|
      ≤ 2 * Real.pi * ((i : ℝ) + 1) * dist₁ θ 0 := by
    refine le_trans (abs_sin_le_two_pi_dist (θ * ((i : ℝ) + 1))) ?_
    nlinarith only [hpos, dist₁_natMul_le θ i, (Nat.cast_nonneg _ : 0 ≤ ↑i)]
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos,
    show 2 * Real.pi * θ * ((i : ℝ) + 1) = 2 * Real.pi * (θ * ((i : ℝ) + 1)) by ring]
  linarith only [hkey]

/-- **The uniform arm of (7.2).**  `|R_K θ| ≤ 1/2 + 2K‖θ‖`, valid at every real `θ`
(including the integers, where it reads `|R_K θ| = 1/2`). -/
theorem norm_sawtoothRem_le_linear (K : ℕ) (θ : ℝ) :
    ‖sawtoothRem K θ‖ ≤ 1 / 2 + 2 * (K : ℝ) * dist₁ θ 0 := by
  rw [norm_sawtoothRem_eq]
  unfold remReal
  have hpsi : |sawtooth θ| ≤ 1 / 2 := by
    unfold sawtooth
    rw [abs_le]
    constructor
    · linarith [Int.fract_nonneg θ]
    · linarith [Int.fract_lt_one θ]
  have hsum : |∑ m ∈ Finset.range (K + 1),
      Real.sin (2 * Real.pi * θ * m) / (Real.pi * m)| ≤ 2 * (K : ℝ) * dist₁ θ 0 := by
    rw [Finset.sum_range_succ' (fun m : ℕ => Real.sin (2 * Real.pi * θ * m) / (Real.pi * m)) K]
    simp only [Nat.cast_zero, mul_zero, Real.sin_zero, mul_zero, zero_div, add_zero]
    calc |∑ i ∈ Finset.range K,
            Real.sin (2 * Real.pi * θ * ((i : ℕ) + 1 : ℕ)) / (Real.pi * ((i : ℕ) + 1 : ℕ))|
        ≤ ∑ i ∈ Finset.range K,
            |Real.sin (2 * Real.pi * θ * ((i : ℕ) + 1 : ℕ)) / (Real.pi * ((i : ℕ) + 1 : ℕ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range K, 2 * dist₁ θ 0 := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have := abs_term_le θ i
          push_cast
          exact this
      _ = 2 * (K : ℝ) * dist₁ θ 0 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  calc |sawtooth θ + ∑ m ∈ Finset.range (K + 1),
          Real.sin (2 * Real.pi * θ * m) / (Real.pi * m)|
      ≤ |sawtooth θ| + |∑ m ∈ Finset.range (K + 1),
          Real.sin (2 * Real.pi * θ * m) / (Real.pi * m)| := abs_add_le _ _
    _ ≤ 1 / 2 + 2 * (K : ℝ) * dist₁ θ 0 := add_le_add hpsi hsum

/-! ### The sharp arm: `|R_K θ| ≤ (π(K+1)‖θ‖)⁻¹` off the integers -/

/-- Jordan's inequality in the form `2‖x‖ ≤ sin(πx)` on `[0,1]`. -/
private lemma two_dist_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    2 * dist₁ x 0 ≤ Real.sin (Real.pi * x) := by
  have hle_x : dist₁ x 0 ≤ x := by
    have := dist₁_le_abs x 0
    rwa [sub_zero, abs_of_nonneg hx0] at this
  have hle_1x : dist₁ x 0 ≤ 1 - x := by
    have h1 : dist₁ x 0 = dist₁ x 1 := by
      have := dist₁_add_int_right x 0 1
      simpa using this.symm
    have h2 := dist₁_le_abs x 1
    rw [← h1] at h2
    rcases le_or_gt x 1 with h | h
    · rwa [abs_of_nonpos (by linarith), neg_sub] at h2
    · linarith [dist₁_nonneg x 0]
  rcases le_or_gt x (1 / 2) with hhalf | hhalf
  · have hj := Real.mul_le_sin (x := Real.pi * x) (by positivity)
      (by nlinarith only [hhalf, Real.pi_pos])
    have : 2 / Real.pi * (Real.pi * x) = 2 * x := by
      field_simp
    rw [this] at hj
    linarith
  · have hsym : Real.sin (Real.pi * x) = Real.sin (Real.pi * (1 - x)) := by
      rw [show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring, Real.sin_pi_sub]
    have hj := Real.mul_le_sin (x := Real.pi * (1 - x)) (by nlinarith only [hx1, Real.pi_pos])
      (by nlinarith only [hhalf, Real.pi_pos])
    have hcalc : 2 / Real.pi * (Real.pi * (1 - x)) = 2 * (1 - x) := by field_simp
    rw [hcalc] at hj
    rw [hsym]
    linarith

/-- The tail block of the sine series, in the form Abel's inequality consumes. -/
private lemma sum_tail_eq (x : ℝ) (K M : ℕ) :
    ∑ i ∈ Finset.range M,
        Real.sin (2 * Real.pi * x * ((i + K + 1 : ℕ) : ℝ)) * (1 / (((i + K : ℕ) : ℝ) + 1))
      = (∑ n ∈ Finset.range (K + 1 + M), Real.sin (2 * Real.pi * x * n) / n)
        - ∑ n ∈ Finset.range (K + 1), Real.sin (2 * Real.pi * x * n) / n := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [Finset.sum_range_succ, ih, show K + 1 + (M + 1) = K + 1 + M + 1 from rfl,
        Finset.sum_range_succ (fun n : ℕ => Real.sin (2 * Real.pi * x * n) / n) (K + 1 + M)]
      have h1 : ((M + K + 1 : ℕ) : ℝ) = ((K + 1 + M : ℕ) : ℝ) := by push_cast; ring
      have h2 : ((M + K : ℕ) : ℝ) + 1 = ((K + 1 + M : ℕ) : ℝ) := by push_cast; ring
      rw [h1, h2]
      ring

/-- `dist₁` is invariant under passing to the fractional part. -/
private lemma dist₁_fract (θ : ℝ) : dist₁ (Int.fract θ) 0 = dist₁ θ 0 := by
  have h := dist₁_add_int_left θ 0 (-⌊θ⌋)
  have hf := Int.floor_add_fract θ
  have he : θ + (((-⌊θ⌋ : ℤ)) : ℝ) = Int.fract θ := by push_cast; linarith
  rwa [he] at h

/-- `sin` is invariant under passing to the fractional part in `2πθm`. -/
private lemma sin_fract (θ : ℝ) (m : ℕ) :
    Real.sin (2 * Real.pi * Int.fract θ * m) = Real.sin (2 * Real.pi * θ * m) := by
  have hf := Int.floor_add_fract θ
  have hfe : Int.fract θ = θ - (⌊θ⌋ : ℝ) := by linarith
  rw [hfe, show 2 * Real.pi * (θ - (⌊θ⌋ : ℝ)) * (m : ℝ)
        = 2 * Real.pi * θ * (m : ℝ) + ((-(⌊θ⌋ * (m : ℕ))) : ℤ) * (2 * Real.pi) by push_cast; ring,
    Real.sin_add_int_mul_two_pi]

/-- `a/(π·m) = (1/π)·(a/m)`, unconditionally (also at `m = 0`). -/
private lemma div_pi_mul (a : ℝ) (m : ℕ) : a / (Real.pi * m) = (1 / Real.pi) * (a / m) := by
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- **The sharp arm of (7.2).**  Off the integers, `|R_K θ| ≤ (π(K+1)‖θ‖)⁻¹`.  This is where
the corpus's `tendsto_sum_sin_div_nat` (the conditionally convergent sawtooth Fourier series)
and Abel's inequality do the work. -/
theorem norm_sawtoothRem_le_dist (K : ℕ) {θ : ℝ} (hθ : dist₁ θ 0 ≠ 0) :
    ‖sawtoothRem K θ‖ ≤ (Real.pi * ((K : ℝ) + 1) * dist₁ θ 0)⁻¹ := by
  have hdx : dist₁ (Int.fract θ) 0 = dist₁ θ 0 := dist₁_fract θ
  have hx0 : 0 < Int.fract θ := by
    rcases lt_or_eq_of_le (Int.fract_nonneg θ) with h | h
    · exact h
    · exact absurd (by rw [← hdx, ← h]; exact dist₁_self 0) hθ
  have hx1 : Int.fract θ < 1 := Int.fract_lt_one θ
  have hxIoo : Int.fract θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
  have hsin : 0 < Real.sin (Real.pi * Int.fract θ) := Salt.MR.sin_pi_mul_pos hxIoo
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hdpos : 0 < dist₁ θ 0 := lt_of_le_of_ne (dist₁_nonneg _ _) (Ne.symm hθ)
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hpin : Real.pi ≠ 0 := hpi.ne'
  have hsn : Real.sin (Real.pi * Int.fract θ) ≠ 0 := hsin.ne'
  have hkn : ((K : ℝ) + 1) ≠ 0 := hK1.ne'
  have hsin2 : 2 * dist₁ θ 0 ≤ Real.sin (Real.pi * Int.fract θ) := by
    rw [← hdx]; exact two_dist_le_sin (le_of_lt hx0) (le_of_lt hx1)
  -- Abel's inequality on the tail of the (conditionally convergent) sine series
  have hS : ∀ N, |∑ i ∈ Finset.range N,
      Real.sin (2 * Real.pi * Int.fract θ * ((i + 1 : ℕ) : ℝ))|
        ≤ 1 / Real.sin (Real.pi * Int.fract θ) := by
    intro N
    rw [show ∑ i ∈ Finset.range N,
          Real.sin (2 * Real.pi * Int.fract θ * ((i + 1 : ℕ) : ℝ))
        = ∑ n ∈ Finset.range (N + 1), Real.sin (2 * Real.pi * Int.fract θ * n) by
      rw [Finset.sum_range_succ' (fun n : ℕ => Real.sin (2 * Real.pi * Int.fract θ * n)) N]
      simp]
    exact Salt.MR.abs_sum_sin_le hxIoo (N + 1)
  have hb0 : ∀ n : ℕ, (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by intro n; positivity
  have hbanti : Antitone (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
    intro i j hij
    have hij' : ((i : ℝ) + 1) ≤ ((j : ℝ) + 1) := by
      have : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      linarith
    simp only [one_div]
    exact inv_anti₀ (by positivity) hij'
  have hblock : ∀ M, |(∑ n ∈ Finset.range (K + 1 + M),
          Real.sin (2 * Real.pi * Int.fract θ * n) / n)
        - ∑ n ∈ Finset.range (K + 1), Real.sin (2 * Real.pi * Int.fract θ * n) / n|
      ≤ 2 * (1 / Real.sin (Real.pi * Int.fract θ)) * (1 / ((K : ℝ) + 1)) := by
    intro M
    have habel := Salt.MR.abs_sum_shift_mul_le_of_bounded hS hb0 hbanti K M
    rwa [sum_tail_eq (Int.fract θ) K M] at habel
  -- pass to the limit with the corpus's sawtooth Fourier series
  have hlim : Filter.Tendsto (fun N => ∑ n ∈ Finset.range N,
      Real.sin (2 * Real.pi * Int.fract θ * n) / n) Filter.atTop
      (nhds (Real.pi * (1 / 2 - Int.fract θ))) := Salt.MR.tendsto_sum_sin_div_nat hxIoo
  have hshift : Filter.Tendsto (fun M => ∑ n ∈ Finset.range (K + 1 + M),
      Real.sin (2 * Real.pi * Int.fract θ * n) / n) Filter.atTop
      (nhds (Real.pi * (1 / 2 - Int.fract θ))) := by
    have h := hlim.comp (Filter.tendsto_add_atTop_nat (K + 1))
    refine h.congr (fun M => ?_)
    simp only [Function.comp_apply]
    rw [show M + (K + 1) = K + 1 + M from by omega]
  have hfinal : |Real.pi * (1 / 2 - Int.fract θ)
        - ∑ n ∈ Finset.range (K + 1), Real.sin (2 * Real.pi * Int.fract θ * n) / n|
      ≤ 2 * (1 / Real.sin (Real.pi * Int.fract θ)) * (1 / ((K : ℝ) + 1)) :=
    le_of_tendsto ((hshift.sub_const _).abs) (Filter.Eventually.of_forall hblock)
  -- assemble
  rw [norm_sawtoothRem_eq]
  have hsum : ∑ m ∈ Finset.range (K + 1), Real.sin (2 * Real.pi * θ * m) / (Real.pi * m)
      = (1 / Real.pi) * ∑ n ∈ Finset.range (K + 1),
          Real.sin (2 * Real.pi * Int.fract θ * n) / n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [← sin_fract θ m, div_pi_mul]
  have hval : remReal K θ
      = (1 / Real.pi) * ((∑ n ∈ Finset.range (K + 1),
            Real.sin (2 * Real.pi * Int.fract θ * n) / n)
          - Real.pi * (1 / 2 - Int.fract θ)) := by
    unfold remReal sawtooth
    rw [hsum]
    field_simp
    ring
  rw [hval, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.pi), abs_sub_comm]
  refine le_trans (mul_le_mul_of_nonneg_left hfinal (by positivity)) ?_
  have hA : (0 : ℝ) < Real.pi * Real.sin (Real.pi * Int.fract θ) * ((K : ℝ) + 1) :=
    mul_pos (mul_pos hpi hsin) hK1
  have hB : (0 : ℝ) < Real.pi * ((K : ℝ) + 1) * dist₁ θ 0 :=
    mul_pos (mul_pos hpi hK1) hdpos
  rw [inv_eq_one_div,
    show (1 / Real.pi) * (2 * (1 / Real.sin (Real.pi * Int.fract θ)) * (1 / ((K : ℝ) + 1)))
      = 2 / (Real.pi * Real.sin (Real.pi * Int.fract θ) * ((K : ℝ) + 1)) by field_simp,
    div_le_div_iff₀ hA hB]
  linarith only [mul_le_mul_of_nonneg_left hsin2 (le_of_lt (mul_pos hpi hK1))]

/-- **(7.2), the majorant half.**  N7 quotes this as (7.2)'s error term: for `K ≥ 1` and every
real `θ`,

`‖R_K θ‖ ≤ (5/2) · Min(1/(K‖θ‖), 1)`

with the majorant in the §D5 degenerate-split form (`sawtoothMajorant`).  The constant `5/2` is
explicit and unconditional; the two arms are `norm_sawtoothRem_le_dist` (which gives the sharper
`(π(K+1)‖θ‖)⁻¹`) and `norm_sawtoothRem_le_linear`. -/
theorem norm_sawtoothRem_le {K : ℕ} (hK : 1 ≤ K) (θ : ℝ) :
    ‖sawtoothRem K θ‖ ≤ (5 / 2) * sawtoothMajorant K θ := by
  have hKR : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hd0 : 0 ≤ dist₁ θ 0 := dist₁_nonneg _ _
  have hdhalf : dist₁ θ 0 ≤ 1 / 2 := dist₁_le_half θ 0
  unfold sawtoothMajorant
  by_cases hz : dist₁ θ 0 = 0
  · rw [if_pos hz, mul_one]
    have h := norm_sawtoothRem_le_linear K θ
    rw [hz] at h
    linarith
  · rw [if_neg hz]
    have hdpos : 0 < dist₁ θ 0 := lt_of_le_of_ne hd0 (Ne.symm hz)
    have hpos : (0 : ℝ) < (K : ℝ) * dist₁ θ 0 := by nlinarith only [hKR, hd0, hdpos]
    have hinv : ((K : ℝ) * dist₁ θ 0)⁻¹ * ((K : ℝ) * dist₁ θ 0) = 1 := inv_mul_cancel₀ hpos.ne'
    have hinvpos : (0 : ℝ) < ((K : ℝ) * dist₁ θ 0)⁻¹ := inv_pos.mpr hpos
    rcases le_or_gt ((K : ℝ) * dist₁ θ 0) 1 with hsmall | hbig
    · -- the `min` is `1`
      have hmin : min (((K : ℝ) * dist₁ θ 0)⁻¹) 1 = 1 := by
        refine min_eq_right ?_
        linarith only [hinv, mul_nonneg (le_of_lt hinvpos) (sub_nonneg.mpr hsmall)]
      rw [hmin, mul_one]
      have h := norm_sawtoothRem_le_linear K θ
      linarith
    · -- the `min` is `(K‖θ‖)⁻¹`
      have hmin : min (((K : ℝ) * dist₁ θ 0)⁻¹) 1 = ((K : ℝ) * dist₁ θ 0)⁻¹ := by
        refine min_eq_left ?_
        linarith only [hinv, mul_nonneg (le_of_lt hinvpos) (le_of_lt (sub_pos.mpr hbig))]
      rw [hmin]
      refine le_trans (norm_sawtoothRem_le_dist K hz) ?_
      have hp3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have h1 : ((2 : ℝ) / 5) * (K : ℝ) ≤ Real.pi * ((K : ℝ) + 1) := by nlinarith
      have hgoal : ((2 : ℝ) / 5) * ((K : ℝ) * dist₁ θ 0)
          ≤ Real.pi * ((K : ℝ) + 1) * dist₁ θ 0 := by
        calc ((2 : ℝ) / 5) * ((K : ℝ) * dist₁ θ 0) = (((2 : ℝ) / 5) * (K : ℝ)) * dist₁ θ 0 := by
              ring
          _ ≤ (Real.pi * ((K : ℝ) + 1)) * dist₁ θ 0 := mul_le_mul_of_nonneg_right h1 hd0
          _ = Real.pi * ((K : ℝ) + 1) * dist₁ θ 0 := by ring
      have h25 : (5 / 2 : ℝ) * ((K : ℝ) * dist₁ θ 0)⁻¹
          = (((2 : ℝ) / 5) * ((K : ℝ) * dist₁ θ 0))⁻¹ := by
        simp only [mul_inv]
        rw [show ((2 : ℝ) / 5)⁻¹ = 5 / 2 by norm_num]
      rw [h25]
      exact inv_anti₀ (by linarith only [hbig, hdpos, hdhalf]) hgoal

end Salt.Weil
