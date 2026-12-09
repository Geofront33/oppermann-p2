import WeightedFrequencyCollision
import OddCollisionBudget
import ImprovedFrequencyBlockPowers
import Batteries.Tactic.OpenPrivate

namespace OppermannP2.WeightedOddBlock

open Finset Real LegendreP2.Bilinear
open scoped ComplexConjugate
open OddCollisionBudget (cut rectangle_square_of_diagonal)
open MonotoneGateBlockFourierAudit (blockPhase)
open MonotoneGateBlockTestAudit (block_norm_eq_oscillation)
open ScoreSieveFrequencyRectangleExperiment (signed frequencyPrice)
open ScoreSieveFrequencyBoxExperiment (diagonal positive)
open ImprovedFrequencyBlockPowers (powers inverseBase threeQuartersPrice)
open DeterminantCorrelation (positiveCost inverseCost)
open private sqrt_add_upper from OppermannP2.Analytic.HeadTail.ScoreSieveFrequencyKernelExperiment

noncomputable section

def logPrice (N K : ℝ) : ℝ := 3.8+0.481*min (log N) (log K)

def diagonalBase (P N : ℕ) (E : ℝ) : ℝ := sqrt (E*P/(4*(N:ℝ)))

def offCoeff (M N : ℕ) (X E rho s : ℝ) : ℝ :=
  if s=1/2 then sqrt 2*inverseBase M N X E rho
  else if s=3/4 then threeQuartersPrice M N X E rho
  else positive M N X E rho

theorem offCoeff_nonneg (M N : ℕ) (X E rho : ℝ) (rho0 : 0 ≤ rho) (s : ℝ) :
    0 ≤ offCoeff M N X E rho s := by
  unfold offCoeff threeQuartersPrice inverseBase positive
  split_ifs <;> positivity

theorem off_price_eq (M N : ℕ) (X E rho k : ℝ) :
    frequencyPrice powers (offCoeff M N X E rho) k =
      sqrt 2*inverseBase M N X E rho*k^(1/2:ℝ)+threeQuartersPrice M N X E rho*k^(3/4:ℝ)+
        positive M N X E rho*k^(5/4:ℝ) := by
  unfold offCoeff frequencyPrice powers
  rw [sum_insert (by norm_num),sum_insert (by norm_num),sum_singleton]
  norm_num
  ring

theorem rectangle_square {P N K : ℕ} {X t E rho : ℝ}
    (pp : 0 < P) (size : 16 ≤ N) (even : Even N) (kp : 0 < K)
    (xp : 0 < X) (tl : X/2 ≤ t) (tu : t ≤ X)
    (I J U : Finset ℕ) (a : ℕ → ℂ) (b : (ℕ×ℕ) → ℂ) (stop : (ℕ×ℕ) → ℕ)
    (long : I ⊆ Ico (2*P) (4*P)) (odd : ∀ m ∈ I, Odd m)
    (recip : (∑ m ∈ I, ‖a m/(m:ℂ)‖^2) ≤ E)
    (short : ∀ d ∈ J, N ≤ d ∧ d < 2*N ∧ Odd d)
    (freq : ∀ k ∈ U, 0 < k ∧ k < 2*K) (cardU : U.card ≤ K)
    (coeff : ∀ q ∈ J ×ˢ U, ‖b q‖ ≤ 1/(q.1:ℝ))
    (cardJ : (J.card:ℝ) ≤ rho*N) :
    ‖MonotoneGateOscillationAudit.oscillation I (J ×ˢ U) a b stop t‖^2 ≤
      E*((P:ℝ)*((K:ℝ)/(4*N)*logPrice N K) +
        rho^2*((K:ℝ)^2*positiveCost (2*P) N K X +
          inverseCost (2*P) N X*(2*K+4*K*sqrt ((K:ℝ)/N)))) := by
  have np : 0 < N := by omega
  have nr : (0:ℝ) < N := by exact_mod_cast np
  have pos (q) (hq : q ∈ J ×ˢ U) : (0:ℝ) < q.1 := by
    exact_mod_cast np.trans_le (short _ (mem_product.mp hq).1).1
  have coarse (q) (hq : q ∈ J ×ˢ U) : ‖b q‖ ≤ 1/(N:ℝ) :=
    (coeff q hq).trans (one_div_le_one_div_of_le nr (by exact_mod_cast (short _ (mem_product.mp hq).1).1))
  unfold MonotoneGateOscillationAudit.oscillation
  apply rectangle_square_of_diagonal pp np xp tl tu I J U a b stop long odd recip short freq cardU coarse cardJ
  let S := J ×ˢ U
  have weightedCap := WeightedFrequencyCollision.weighted_matches J U size even kp short
    (fun k hk => (freq k hk).1) (fun k hk => (freq k hk).2) cardU
  change (∑ q ∈ S,∑ v ∈ S, if q.2*v.1=v.2*q.1 then ‖b q‖*‖b v‖*
    ‖cut P (min (2*P) (min (stop q/2) (stop v/2))) (t*((q.2:ℝ)/q.1-(v.2:ℝ)/v.1))‖ else 0) ≤ _
  calc
    _ ≤ ∑ q ∈ S,∑ v ∈ S, (P:ℝ)*(if q.2*v.1=v.2*q.1 then (1:ℝ)/((q.1:ℝ)*v.1) else 0) := by
      apply sum_le_sum
      intro q hq
      apply sum_le_sum
      intro v hv
      split_ifs with equal
      · have er : (q.2:ℝ)*v.1=(v.2:ℝ)*q.1 := by exact_mod_cast equal
        rw [(div_eq_div_iff (pos q hq).ne' (pos v hv).ne').mpr er,sub_self,mul_zero]
        have zero := OddReciprocalPhase.zero_cut_norm (P:=P)
          (show min (2*P) (min (stop q/2) (stop v/2)) ≤ 2*P from min_le_left _ _)
        have cap := mul_le_mul (coeff q hq) (coeff v hv) (norm_nonneg _) (by positivity)
        have prod := mul_le_mul cap zero (norm_nonneg _) (by positivity)
        simpa [cut,div_eq_mul_inv,mul_inv,mul_assoc,mul_comm,mul_left_comm] using prod
      · simp
    _ = (P:ℝ)*∑ q ∈ S,∑ v ∈ S, if q.2*v.1=v.2*q.1 then (1:ℝ)/((q.1:ℝ)*v.1) else 0 := by
      simp only [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left weightedCap (Nat.cast_nonneg _)

private theorem off_power {M N K : ℕ} {X E rho : ℝ}
    (np : 0 < N) (kp : 0 < K) (xp : 0 < X) (E0 : 0 ≤ E) (rho0 : 0 ≤ rho) :
    rho*sqrt (E*((K:ℝ)^2*positiveCost M N K X + inverseCost M N X*(2*K+4*K*sqrt ((K:ℝ)/N))))
      ≤ frequencyPrice powers (offCoeff M N X E rho) K := by
  have h := ImprovedFrequencyBlockPowers.oscillation_power_price (M:=M) np kp xp E0 rho0
  rw [ImprovedFrequencyBlockPowers.price_eq,ImprovedFrequencyBlockPowers.halfPrice] at h
  rw [off_price_eq,←sqrt_eq_rpow (x:=((K:ℕ):ℝ)),mul_add] at *
  linarith only [h]

/-- This block test uses the same original signed triangular-window
mode and coefficients. The varying factor is confined to its diagonal. -/
theorem block_test {P N : ℕ} {X E rho : ℝ} (pp : 0 < P) (size : 16 ≤ N) (even : Even N) (xp : 0 < X)
    (I J : Finset ℕ) (stop : ℕ → ℕ) (long : I ⊆ Ico (2*P) (4*P))
    (odd : ∀ m ∈ I, Odd m) (recip : (∑ m ∈ I,1/(m:ℝ)^2) ≤ E)
    (short : ∀ n ∈ J,N ≤ n ∧ n < 2*N ∧ Odd n) (card : (J.card:ℝ) ≤ rho*N) (rho0 : 0 ≤ rho) :
    ∀ K : ℕ, 0 < K → ∀ U : Finset ℕ, (∀ k ∈ U,0 < k ∧ k < 2*K) → U.card ≤ K →
      ∀ (neg : Bool) (a b : ℕ → ℂ) (w : ℤ → ℂ),
        (∀ m ∈ I, ‖a m‖ ≤ 1) → (∀ n ∈ J, ‖b n‖ ≤ 1) →
        (∀ k ∈ U.map (signed neg), ‖w k‖ ≤ 1) → ∀ t ∈ Set.Icc (X/2) X,
        ‖blockPhase I J (U.map (signed neg)) a b stop w t‖ ≤
          diagonalBase P N E * sqrt (logPrice N K) * (K:ℝ)^(1/2:ℝ) +
            frequencyPrice powers (offCoeff (2*P) N X E rho) K := by
  intro K kp U supp uc neg a b w au bu wu t ht
  rw [block_norm_eq_oscillation]
  have np : 0 < N := by omega
  have E0 := (sum_nonneg (fun (m:ℕ) _ => by positivity : ∀ m ∈ I, 0 ≤ 1/(m:ℝ)^2)).trans recip
  let aa (m : ℕ) := if neg then conj (a m) else a m
  let bb (q : ℕ×ℕ) :=
    if neg then conj (b q.1/(q.1:ℂ)*w (signed neg q.2)) else b q.1/(q.1:ℂ)*w (signed neg q.2)
  have aa_norm (m : ℕ) : ‖aa m‖ = ‖a m‖ := by by_cases h : neg <;> simp [aa,h]
  have bb_norm (q : ℕ×ℕ) : ‖bb q‖ = ‖b q.1/(q.1:ℂ)*w (signed neg q.2)‖ := by
    by_cases h : neg <;> simp [bb,h]
  have rc : (∑ m ∈ I, ‖aa m/(m:ℂ)‖^2) ≤ E := by
    refine (sum_le_sum fun m hm => ?_).trans recip
    rw [norm_div,aa_norm,Complex.norm_natCast,div_pow]
    exact div_le_div_of_nonneg_right (by simpa using pow_le_pow_left₀ (norm_nonneg _) (au m hm) 2)
      (by positivity)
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

#print axioms rectangle_square
#print axioms block_test

end
end OppermannP2.WeightedOddBlock
