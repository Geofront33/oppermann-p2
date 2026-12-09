import ImprovedFrequencyRectangular
import OppermannP2.Analytic.HeadTail.MonotoneGateBlockTestAudit
import Batteries.Tactic.OpenPrivate

/-! Separate the new oscillation bound into powers accepted by the signed
triangular Fourier assembly. -/

namespace OppermannP2.ImprovedFrequencyBlockPowers

open Finset Real
open scoped ComplexConjugate
open MonotoneGateBlockTestAudit (BlockTest block_norm_eq_oscillation)
open ScoreSieveFrequencyRectangleExperiment (signed frequencyPrice)
open ScoreSieveFrequencyBoxExperiment (diagonal positive)
open DeterminantCorrelation (positiveCost inverseCost)
open private sqrt_add_upper from OppermannP2.Analytic.HeadTail.ScoreSieveFrequencyKernelExperiment

noncomputable section

def powers : Finset ℝ := {1/2,3/4,5/4}

def inverseBase (M N : ℕ) (X E rho : ℝ) : ℝ := rho*sqrt (E*inverseCost M N X)

def halfPrice (M N : ℕ) (X E rho : ℝ) : ℝ := diagonal M N E/2 + sqrt 2*inverseBase M N X E rho

def threeQuartersPrice (M N : ℕ) (X E rho : ℝ) : ℝ :=
  2*inverseBase M N X E rho/((N:ℝ)^(1/4:ℝ))

def coeff (M N : ℕ) (X E rho s : ℝ) : ℝ :=
  if s=1/2 then halfPrice M N X E rho
  else if s=3/4 then threeQuartersPrice M N X E rho
  else positive M N X E rho

theorem rates (s : ℝ) (hs : s ∈ powers) : 0 < s ∧ s < 2 := by
  norm_num [powers] at hs
  rcases hs with rfl|rfl|rfl <;> norm_num

theorem coeff_nonneg (M N : ℕ) (X E rho : ℝ) (rho0 : 0 ≤ rho) (s : ℝ) :
    0 ≤ coeff M N X E rho s := by
  unfold coeff halfPrice threeQuartersPrice inverseBase diagonal positive
  split_ifs <;> positivity

theorem price_eq (M N : ℕ) (X E rho k : ℝ) :
    frequencyPrice powers (coeff M N X E rho) k =
      halfPrice M N X E rho*k^(1/2:ℝ) + threeQuartersPrice M N X E rho*k^(3/4:ℝ) +
        positive M N X E rho*k^(5/4:ℝ) := by
  unfold frequencyPrice powers coeff
  rw [sum_insert (by norm_num),sum_insert (by norm_num),sum_singleton]
  norm_num
  ring

private theorem sqrt_sqrt_rpow {x : ℝ} (hx : 0 ≤ x) : sqrt (sqrt x) = x^(1/4:ℝ) := by
  rw [sqrt_eq_rpow,sqrt_eq_rpow,← rpow_mul hx]
  norm_num

private theorem positive_shape (M N K : ℕ) (X E : ℝ) (E0 : 0 ≤ E) (XP : 0 < X)
    (KP : 0 < K) :
    sqrt (E*((K:ℝ)^2*positiveCost M N K X)) =
      sqrt (E*32*sqrt (2*X/(M*N)))*(K:ℝ)^(5/4:ℝ) := by
  have kR : (0:ℝ) < K := by exact_mod_cast KP
  have factor : (2:ℝ)*K*X/(M*N) = (2*X/(M*N))*K := by ring
  unfold positiveCost
  rw [factor,sqrt_mul (by positivity : 0 ≤ (2:ℝ)*X/(M*N))]
  rw [show E*((K:ℝ)^2*(32*(sqrt (2*X/(M*N))*sqrt K))) =
    (E*32*sqrt (2*X/(M*N)))*((K:ℝ)^2*sqrt K) by ring,
    sqrt_mul (by positivity : 0 ≤ E*32*sqrt (2*X/(M*N))),
    sqrt_mul (sq_nonneg (K:ℝ)),sqrt_sq kR.le,sqrt_sqrt_rpow kR.le]
  congr 1
  rw [mul_comm,← rpow_add_one kR.ne']
  norm_num

private theorem inverse_shape (N K : ℕ) (NP : 0 < N) (KP : 0 < K) :
    sqrt (2*(K:ℝ)+4*K*sqrt ((K:ℝ)/N)) ≤
      sqrt 2*(K:ℝ)^(1/2:ℝ) + 2/(N:ℝ)^(1/4:ℝ)*(K:ℝ)^(3/4:ℝ) := by
  have kR : (0:ℝ) < K := by exact_mod_cast KP
  have nR : (0:ℝ) < N := by exact_mod_cast NP
  refine (sqrt_add_upper (by positivity) (by positivity)).trans_eq ?_
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2),show (4:ℝ)*K*sqrt ((K:ℝ)/N) =
    4*((K:ℝ)*sqrt ((K:ℝ)/N)) by ring,sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
    show sqrt (4:ℝ) = 2 by norm_num,sqrt_mul kR.le,sqrt_sqrt_rpow (by positivity),
    div_rpow kR.le nR.le,sqrt_eq_rpow (x := (K:ℝ))]
  congr 1
  rw [← mul_div_assoc,← rpow_add kR]
  norm_num
  ring

/-- The two inverse powers arise before any dyadic or Fourier summation. -/
theorem oscillation_power_price {M N K : ℕ} {X E rho : ℝ}
    (np : 0 < N) (kp : 0 < K) (xp : 0 < X) (E0 : 0 ≤ E) (rho0 : 0 ≤ rho) :
    diagonal M N E / 2 * sqrt K +
      rho*sqrt (E*((K:ℝ)^2*positiveCost M N K X + inverseCost M N X*(2*K+4*K*sqrt ((K:ℝ)/N))))
      ≤ frequencyPrice powers (coeff M N X E rho) K := by
  let V := inverseCost M N X
  let J := 2*(K:ℝ)+4*K*sqrt ((K:ℝ)/N)
  have V0 : 0 ≤ V := by unfold V inverseCost; positivity
  have J0 : 0 ≤ J := by unfold J; positivity
  have P0 : 0 ≤ (K:ℝ)^2*positiveCost M N K X := by unfold positiveCost; positivity
  change diagonal M N E/2*sqrt K + rho*sqrt (E*((K:ℝ)^2*positiveCost M N K X+V*J)) ≤ _
  rw [mul_add,← mul_assoc E V]
  have roots := sqrt_add_upper (mul_nonneg E0 P0) (mul_nonneg (mul_nonneg E0 V0) J0)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left roots rho0)).trans ?_
  rw [positive_shape M N K X E E0 xp kp,sqrt_mul (mul_nonneg E0 V0),price_eq]
  have inv := mul_le_mul_of_nonneg_left (inverse_shape N K np kp)
    (by positivity : 0 ≤ rho*sqrt (E*V))
  rw [sqrt_eq_rpow (x := (K:ℝ))]
  unfold halfPrice threeQuartersPrice inverseBase positive
  let A := diagonal M N E/2*(K:ℝ)^(1/2:ℝ)
  let P := rho*sqrt (E*32*sqrt (2*X/(M*N)))*(K:ℝ)^(5/4:ℝ)
  calc
    _ = (A+P)+(rho*sqrt (E*V))*sqrt J := by unfold A P; ring
    _ ≤ (A+P)+(rho*sqrt (E*V))*(sqrt 2*(K:ℝ)^(1/2:ℝ)+
      2/(N:ℝ)^(1/4:ℝ)*(K:ℝ)^(3/4:ℝ)) := add_le_add le_rfl inv
    _ = _ := by unfold A P V; ring

/-- Bridge to both signs of the actual gated block test. -/
theorem block_test {M N : ℕ} {X E rho : ℝ} (mp : 0 < M) (np : 0 < N) (xp : 0 < X)
    (I J : Finset ℕ) (stop : ℕ → ℕ) (long : I ⊆ Ico M (2*M))
    (recip : (∑ m ∈ I,1/(m:ℝ)^2) ≤ E)
    (short : ∀ n ∈ J,N ≤ n ∧ n < 2*N ∧ Odd n) (card : (J.card:ℝ) ≤ rho*N) (rho0 : 0 ≤ rho) :
    BlockTest I J stop (X/2) X powers (coeff M N X E rho) := by
  intro K kp U supp uc neg a b w au bu wu t ht
  rw [block_norm_eq_oscillation]
  have E0 := (sum_nonneg (fun (m:ℕ) _ => by positivity : ∀ m ∈ I, 0 ≤ 1/(m:ℝ)^2)).trans recip
  have nP : (0:ℝ)<N := by exact_mod_cast np
  let aa (m : ℕ) := if neg then conj (a m) else a m
  let bb (q : ℕ×ℕ) :=
    if neg then conj (b q.1/(q.1:ℂ)*w (signed neg q.2)) else b q.1/(q.1:ℂ)*w (signed neg q.2)
  have aa' (m : ℕ) : ‖aa m‖ = ‖a m‖ := by by_cases h : neg <;> simp [aa,h]
  have bb' (q : ℕ×ℕ) : ‖bb q‖ = ‖b q.1/(q.1:ℂ)*w (signed neg q.2)‖ := by
    by_cases h : neg <;> simp [bb,h]
  have rc : (∑ m ∈ I, ‖aa m/(m:ℂ)‖^2) ≤ E := by
    refine (sum_le_sum fun m hm => ?_).trans recip
    rw [norm_div,aa',Complex.norm_natCast,div_pow]
    exact div_le_div_of_nonneg_right (by simpa using pow_le_pow_left₀ (norm_nonneg _) (au m hm) 2)
      (by positivity)
  have bcap : ∀ q ∈ J ×ˢ U, ‖bb q‖ ≤ 1/(N:ℝ) := by
    intro q hq
    obtain ⟨qj,qu⟩ := mem_product.mp hq
    have q0 : (0:ℝ)<q.1 := by exact_mod_cast np.trans_le (short _ qj).1
    have wmem : signed neg q.2 ∈ U.map (signed neg) := mem_map.mpr ⟨_,qu,rfl⟩
    rw [bb',norm_mul,norm_div,Complex.norm_natCast]
    calc
      _ ≤ ‖b q.1‖/(q.1:ℝ) := mul_le_of_le_one_right (by positivity) (wu _ wmem)
      _ ≤ 1/(q.1:ℝ) := div_le_div_of_nonneg_right (bu _ qj) q0.le
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) nP (by exact_mod_cast (short _ qj).1)
  exact (ImprovedFrequencyRectangular.oscillation_box mp np xp ht.1 ht.2 I J U aa bb
    (fun q => stop q.1) long rc short supp uc bcap card rho0).trans (oscillation_power_price np kp xp E0 rho0)

#print axioms oscillation_power_price
#print axioms block_test

end
end OppermannP2.ImprovedFrequencyBlockPowers
