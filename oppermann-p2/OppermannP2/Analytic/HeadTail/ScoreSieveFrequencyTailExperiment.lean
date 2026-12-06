import OppermannP2.Analytic.HeadTail.ScoreSieveDyadicFrequencyExperiment

/-! Geometric collection of all oscillatory Fourier tails. This is
independent of the coefficient tensor and accepts any finite list of
powers less than two. -/

namespace OppermannP2.ScoreSieveFrequencyTailExperiment

open Finset Real
open ScoreSieveDyadicFrequencyExperiment

private theorem scaled_rpow (H : ℝ) (hp : 0 < H) (s : ℝ) (j : ℕ) :
    (H*2^j)^s/(H*2^j)^2 = H^s/H^2*((2:ℝ)^(s-2))^j := by
  calc
    _ = (H*2^j)^(s-2) := by rw [rpow_sub (by positivity),rpow_two]
    _ = H^(s-2)*((2:ℝ)^j)^(s-2) := mul_rpow hp.le (by positivity)
    _ = _ := by
      rw [rpow_sub hp,rpow_two]
      congr 1
      calc
        ((2:ℝ)^j)^(s-2) = ((2:ℝ)^(j:ℝ))^(s-2) := by rw [rpow_natCast]
        _ = (2:ℝ)^((j:ℝ)*(s-2)) := (rpow_mul (by norm_num) _ _).symm
        _ = (2:ℝ)^((s-2)*(j:ℝ)) := by rw [mul_comm]
        _ = _ := by rw [rpow_mul (by norm_num : (0:ℝ) ≤ 2),rpow_natCast]

/-- A signed low band and all longer bands cost a single sum of
geometric moments. The low-band allowance may be zero. -/
theorem sum_bands {f : ℤ→ℂ} {v : ℂ} (series : HasSum f v) (zero : f 0=0)
    {H : ℕ} (hp : 0 < H) (P : Finset ℝ) (A : ℝ→ℝ)
    (A0 : ∀ s∈P,0≤A s) (rates : ∀ s∈P,s<2) {B C : ℝ} (C0 : 0 ≤ C)
    (lo : ‖∑ k∈Ico 1 H,f k‖ + ‖∑ k∈Ico 1 H,f (-k:ℤ)‖ ≤ B)
    (band : ∀ i : ℕ,
      ‖∑ k∈Ico (H*2^i) (H*2^(i+1)),f k‖ +
        ‖∑ k∈Ico (H*2^i) (H*2^(i+1)),f (-k:ℤ)‖ ≤
      C*∑ s∈P, A s*((H:ℝ)*2^i)^s/((H:ℝ)*2^i)^2) :
    ‖v‖ ≤ B+C*∑ s∈P, A s*(H:ℝ)^s/(H:ℝ)^2/(1-(2:ℝ)^(s-2)) := by
  have hpr : (0:ℝ)<H := by exact_mod_cast hp
  let weight (i : ℕ) := C*∑ s∈P, A s*((H:ℝ)*2^i)^s/((H:ℝ)*2^i)^2
  refine signed_blocks_le series zero hp weight lo band (fun j => ?_)
  apply add_le_add le_rfl
  have fact (s : ℝ) (i : ℕ) : A s*((H:ℝ)*2^i)^s/((H:ℝ)*2^i)^2 =
      A s*(H:ℝ)^s/(H:ℝ)^2*((2:ℝ)^(s-2))^i := by
    rw [mul_div_assoc,scaled_rpow H hpr s i]
    ring
  simp only [weight,←mul_sum, fact]
  apply mul_le_mul_of_nonneg_left _ C0
  rw [sum_comm]
  apply sum_le_sum
  intro s hs
  apply geometric_budget (by positivity)
  · exact (rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
      (show s-2 < 0 by linarith only [rates s hs])).trans_eq (rpow_zero _)
  · exact div_nonneg (mul_nonneg (A0 s hs) (by positivity)) (by positivity)

#print axioms sum_bands

end OppermannP2.ScoreSieveFrequencyTailExperiment
