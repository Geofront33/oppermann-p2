import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OppermannP2.D9FullFrequency

/-- In the truncated Fourier sum, two independent tent shifts preserve a
nonzero integer determinant. This permits the entire diagonal to be
evaluated in the original quadratic form. -/
theorem shiftedPhase_lower (X r N K t s₁ s₂ : ℝ) (k₁ k₂ d₁ d₂ : ℤ)
    (hX : 0 ≤ X) (hr : 0 ≤ r) (hN : 0 < N) (hK : 0 ≤ K)
    (ht : X / 4 ≤ t) (hs₁ : |s₁| ≤ r / 2) (hs₂ : |s₂| ≤ r / 2)
    (hk₁ : |(k₁ : ℝ)| ≤ K) (hk₂ : |(k₂ : ℝ)| ≤ K)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hN₁ : (d₁ : ℝ) ≤ 2 * N)
    (hN₂ : (d₂ : ℝ) ≤ 2 * N) (hcap : 2 * r * K * N ≤ X / 8)
    (hdet : k₁ * d₂ - k₂ * d₁ ≠ 0) :
    X * |((k₁ * d₂ - k₂ * d₁ : ℤ) : ℝ)| / (32 * N ^ 2) ≤
      |(t * ((k₁ * d₂ - k₂ * d₁ : ℤ) : ℝ) + (s₁ * k₁ * d₂ - s₂ * k₂ * d₁)) /
        ((d₁ : ℝ) * d₂)| := by
  let Δ : ℝ := ((k₁ * d₂ - k₂ * d₁ : ℤ) : ℝ)
  let E : ℝ := s₁ * k₁ * d₂ - s₂ * k₂ * d₁
  have hd₁' : 0 < (d₁ : ℝ) := by exact_mod_cast hd₁
  have hd₂' : 0 < (d₂ : ℝ) := by exact_mod_cast hd₂
  have ht' : 0 ≤ t := by linarith
  have hdeltaInt : 1 ≤ |k₁ * d₂ - k₂ * d₁| := by
    rcases lt_or_gt_of_ne hdet with h | h
    · rw [abs_of_neg h]
      omega
    · rw [abs_of_pos h]
      omega
  have hdelta : 1 ≤ |Δ| := by
    dsimp [Δ]
    exact_mod_cast hdeltaInt
  have oneShift (s : ℝ) (k d : ℤ) (hs : |s| ≤ r / 2)
      (hk : |(k : ℝ)| ≤ K) (hd : 0 < (d : ℝ)) (hNd : (d : ℝ) ≤ 2 * N) :
      |s * k * d| ≤ r * K * N := by
    rw [abs_mul, abs_mul, abs_of_pos hd]
    have h₁ := mul_le_mul hs hk (abs_nonneg _) (by linarith)
    have h₂ := mul_le_mul h₁ hNd hd.le (by positivity : 0 ≤ r / 2 * K)
    nlinarith only [h₂]
  have hE : |E| ≤ X / 8 := calc
    |E| ≤ |s₁ * k₁ * d₂| + |s₂ * k₂ * d₁| := abs_sub _ _
    _ ≤ 2 * r * K * N := by
      linarith [oneShift s₁ k₁ d₂ hs₁ hk₁ hd₂' hN₂,
        oneShift s₂ k₂ d₁ hs₂ hk₂ hd₁' hN₁]
    _ ≤ X / 8 := hcap
  have hlo := abs_sub_abs_le_abs_sub (t * Δ) (-E)
  rw [abs_neg, abs_mul, abs_of_nonneg ht', sub_neg_eq_add] at hlo
  have main : X * |Δ| / 8 ≤ |t * Δ + E| := by
    nlinarith only [hlo, hE, mul_le_mul_of_nonneg_right ht (abs_nonneg Δ),
      mul_le_mul_of_nonneg_left hdelta hX]
  have den : 0 < (d₁ : ℝ) * d₂ := mul_pos hd₁' hd₂'
  have bound : (d₁ : ℝ) * d₂ ≤ 4 * N ^ 2 := by
    calc
      (d₁ : ℝ) * d₂ ≤ (2 * N) * (2 * N) :=
        mul_le_mul hN₁ hN₂ hd₂'.le (by positivity)
      _ = 4 * N ^ 2 := by ring
  change X * |Δ| / (32 * N ^ 2) ≤ |(t * Δ + E) / ((d₁ : ℝ) * d₂)|
  rw [abs_div, abs_of_pos den]
  calc
    X * |Δ| / (32 * N ^ 2) = (X * |Δ| / 8) / (4 * N ^ 2) := by
      rw [div_div]
      congr 1
      ring
    _ ≤ (X * |Δ| / 8) / ((d₁ : ℝ) * d₂) :=
      div_le_div_of_nonneg_left (by positivity) den bound
    _ ≤ _ := div_le_div_of_nonneg_right main den.le

#print axioms shiftedPhase_lower

end OppermannP2.D9FullFrequency
