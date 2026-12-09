import WeightedOddBlock
import Batteries.Tactic.OpenPrivate

namespace OppermannP2.WeightedOddEnergyBlock

open Finset Real LegendreP2.Bilinear
open scoped ComplexConjugate
open WeightedOddBlock (logPrice diagonalBase offCoeff rectangle_square)
open private off_power from WeightedOddBlock
open MonotoneGateBlockFourierAudit (blockPhase)
open MonotoneGateBlockTestAudit (block_norm_eq_oscillation)
open ScoreSieveFrequencyRectangleExperiment (signed frequencyPrice)
open ScoreSieveFrequencyBoxExperiment (diagonal positive)
open ImprovedFrequencyBlockPowers (powers inverseBase threeQuartersPrice)
open DeterminantCorrelation (positiveCost inverseCost)
open private sqrt_add_upper from OppermannP2.Analytic.HeadTail.ScoreSieveFrequencyKernelExperiment

noncomputable section

/-! The signed block remembers the energy of the coefficient it receives. -/

theorem block_test {P N : ℕ} {X E rho : ℝ} (pp : 0 < P) (size : 16 ≤ N) (even : Even N) (xp : 0 < X)
    (I J : Finset ℕ) (stop : ℕ → ℕ) (long : I ⊆ Ico (2*P) (4*P))
    (odd : ∀ m ∈ I, Odd m)
    (short : ∀ n ∈ J,N ≤ n ∧ n < 2*N ∧ Odd n) (card : (J.card:ℝ) ≤ rho*N) (rho0 : 0 ≤ rho) :
    ∀ K : ℕ, 0 < K → ∀ U : Finset ℕ, (∀ k ∈ U,0 < k ∧ k < 2*K) → U.card ≤ K →
      ∀ (neg : Bool) (a b : ℕ → ℂ) (w : ℤ → ℂ),
        ((∑ m ∈ I, ‖a m/(m:ℂ)‖^2) ≤ E) → (∀ n ∈ J, ‖b n‖ ≤ 1) →
        (∀ k ∈ U.map (signed neg), ‖w k‖ ≤ 1) → ∀ t ∈ Set.Icc (X/2) X,
        ‖blockPhase I J (U.map (signed neg)) a b stop w t‖ ≤
          diagonalBase P N E * sqrt (logPrice N K) * (K:ℝ)^(1/2:ℝ) +
            frequencyPrice powers (offCoeff (2*P) N X E rho) K := by
  intro K kp U supp uc neg a b w energy bu wu t ht
  rw [block_norm_eq_oscillation]
  have np : 0 < N := by omega
  have E0 := (sum_nonneg (fun m _ => sq_nonneg ‖a m/(m:ℂ)‖)).trans energy
  let aa (m : ℕ) := if neg then conj (a m) else a m
  let bb (q : ℕ×ℕ) :=
    if neg then conj (b q.1/(q.1:ℂ)*w (signed neg q.2)) else b q.1/(q.1:ℂ)*w (signed neg q.2)
  have aa_norm (m : ℕ) : ‖aa m‖ = ‖a m‖ := by by_cases h : neg <;> simp [aa,h]
  have bb_norm (q : ℕ×ℕ) : ‖bb q‖ = ‖b q.1/(q.1:ℂ)*w (signed neg q.2)‖ := by
    by_cases h : neg <;> simp [bb,h]
  have rc : (∑ m ∈ I, ‖aa m/(m:ℂ)‖^2) ≤ E := by
    simpa only [norm_div,aa_norm] using energy
  have bcap (q) (hq : q ∈ J ×ˢ U) : ‖bb q‖ ≤ 1/(q.1:ℝ) := by
    obtain ⟨qj,qu⟩ := mem_product.mp hq
    have q0 : (0:ℝ)<q.1 := by exact_mod_cast np.trans_le (short _ qj).1
    have wmem : signed neg q.2 ∈ U.map (signed neg) := mem_map.mpr ⟨_,qu,rfl⟩
    rw [bb_norm,norm_mul,norm_div,Complex.norm_natCast]
    exact (mul_le_of_le_one_right (by positivity) (wu _ wmem)).trans
      (div_le_div_of_nonneg_right (bu _ qj) q0.le)
  have square := rectangle_square pp size even kp xp ht.1 ht.2 I J U aa bb (fun q => stop q.1)
    long odd rc short supp uc bcap card
  have d0 : 0 ≤ logPrice (N:ℝ) (K:ℝ) := by
    unfold logPrice
    have a : 0 ≤ log (N:ℝ) := log_nonneg (by exact_mod_cast np)
    have b : 0 ≤ log (K:ℝ) := log_nonneg (by exact_mod_cast kp)
    positivity [le_min a b]
  let B := (K:ℝ)^2*positiveCost (2*P) N K X +
    inverseCost (2*P) N X*(2*K+4*K*sqrt ((K:ℝ)/N))
  have B0 : 0 ≤ B := by unfold B positiveCost inverseCost; positivity
  have d : E*((P:ℝ)*((K:ℝ)/(4*N)*logPrice N K)+rho^2*B) =
      (E*P/(4*(N:ℝ)))*logPrice N K*K + (rho^2)*(E*B) := by ring
  rw [d] at square
  have raw := (sqrt_le_sqrt square)
  rw [sqrt_sq (norm_nonneg _)] at raw
  refine raw.trans ((sqrt_add_upper (by positivity) (by positivity)).trans ?_)
  rw [sqrt_mul (by positivity : 0 ≤ (E*P/(4*(N:ℝ)))*logPrice N K),
    sqrt_mul (by positivity : 0 ≤ E*P/(4*(N:ℝ))),sqrt_mul (sq_nonneg rho),sqrt_sq rho0]
  exact add_le_add (by rw [sqrt_eq_rpow (x:=(K:ℝ))]; rfl) (off_power np kp xp E0 rho0)

#print axioms block_test

end
end OppermannP2.WeightedOddEnergyBlock
