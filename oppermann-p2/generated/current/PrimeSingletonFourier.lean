import WeightedOddTent
import PrimeFrequencyCollision

/-! The old tent Fourier transport needs a block estimate. On the prime
short axis only its diagonal coefficient changes. -/

namespace OppermannP2.PrimeSingletonFourier

open Finset Real LegendreP2 LegendreP2.Bilinear
open scoped ComplexConjugate
open OddCollisionBudget (cut rectangle_square_of_diagonal)
open MonotoneGateBlockFourierAudit (blockPhase)
open MonotoneGateBlockTestAudit (block_norm_eq_oscillation)
open ScoreSieveFrequencyRectangleExperiment (signed frequencyPrice)
open ScoreSieveFrequencyBoxExperiment (diagonal positive)
open ImprovedFrequencyBlockPowers (powers inverseBase threeQuartersPrice)
open DeterminantCorrelation (positiveCost inverseCost)
open private sqrt_add_upper from OppermannP2.Analytic.HeadTail.ScoreSieveFrequencyKernelExperiment

open WeightedOddBlock (diagonalBase offCoeff offCoeff_nonneg off_price_eq)
open private off_power from WeightedOddBlock
open MonotoneGateBlockFourierAudit (rectangle)
open ScoreSieveFrequencyCutoffExperiment (fee emptyLowFee cutoff_fee empty_low_fee)
open ScoreSievePrefixFrequencyFeesExperiment (high_half high_fiveQuarters low_half low_fiveQuarters)
open ImprovedFrequencyBlockPowers (rates)
open private doubleQ from OppermannP2.Analytic.HeadTail.ScoreSievePrefixFourierKernelExperiment

noncomputable section

theorem rectangle_square {P N K : ℕ} {X t E rho sigma : ℝ}
    (pp : 0 < P) (np : 0 < N) (_kp : 0 < K)
    (xp : 0 < X) (tl : X/2 ≤ t) (tu : t ≤ X)
    (I J U : Finset ℕ) (a : ℕ → ℂ) (b : (ℕ×ℕ) → ℂ) (stop : (ℕ×ℕ) → ℕ)
    (long : I ⊆ Ico (2*P) (4*P)) (odd : ∀ m ∈ I, Odd m)
    (recip : (∑ m ∈ I, ‖a m/(m:ℂ)‖^2) ≤ E)
    (short : ∀ d ∈ J, N ≤ d ∧ d < 2*N ∧ Odd d)
    (freq : ∀ k ∈ U, 0 < k ∧ k < 2*K) (cardU : U.card ≤ K)
    (coeff : ∀ q ∈ J ×ˢ U, ‖b q‖ ≤ 1/(q.1:ℝ))
    (cardJ : (J.card:ℝ) ≤ rho*N) (prime : ∀ d ∈ J,d.Prime)
    (sigma0 : 0 ≤ sigma) (primeDensity : (J.card:ℝ) ≤ sigma*N) :
    ‖MonotoneGateOscillationAudit.oscillation I (J ×ˢ U) a b stop t‖^2 ≤
      E*((P:ℝ)*((K:ℝ)/(4*N)*(4*sigma+8*sigma^2)) +
        rho^2*((K:ℝ)^2*positiveCost (2*P) N K X +
          inverseCost (2*P) N X*(2*K+4*K*sqrt ((K:ℝ)/N)))) := by
  have nr : (0:ℝ) < N := by exact_mod_cast np
  have pos (q) (hq : q ∈ J ×ˢ U) : (0:ℝ) < q.1 := by
    exact_mod_cast np.trans_le (short _ (mem_product.mp hq).1).1
  have coarse (q) (hq : q ∈ J ×ˢ U) : ‖b q‖ ≤ 1/(N:ℝ) :=
    (coeff q hq).trans (one_div_le_one_div_of_le nr (by exact_mod_cast (short _ (mem_product.mp hq).1).1))
  unfold MonotoneGateOscillationAudit.oscillation
  apply rectangle_square_of_diagonal pp np xp tl tu I J U a b stop long odd recip short freq cardU coarse cardJ
  let S := J ×ˢ U
  have weightedCap := PrimeFrequencyCollision.weighted_matches_prime J U np
    (fun d hd => ⟨prime d hd,(short d hd).1⟩)
    (fun k hk => (freq k hk).1) (fun k hk => (freq k hk).2) cardU sigma0 primeDensity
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

theorem block_test {P N : ℕ} {X E rho sigma : ℝ} (pp : 0 < P) (np : 0 < N) (xp : 0 < X)
    (I J : Finset ℕ) (stop : ℕ → ℕ) (long : I ⊆ Ico (2*P) (4*P))
    (odd : ∀ m ∈ I, Odd m) (recip : (∑ m ∈ I,1/(m:ℝ)^2) ≤ E)
    (short : ∀ n ∈ J,N ≤ n ∧ n < 2*N ∧ Odd n) (card : (J.card:ℝ) ≤ rho*N) (rho0 : 0 ≤ rho)
    (prime : ∀ d ∈ J,d.Prime) (sigma0 : 0 ≤ sigma) (primeDensity : (J.card:ℝ) ≤ sigma*N) :
    ∀ K : ℕ, 0 < K → ∀ U : Finset ℕ, (∀ k ∈ U,0 < k ∧ k < 2*K) → U.card ≤ K →
      ∀ (neg : Bool) (a b : ℕ → ℂ) (w : ℤ → ℂ),
        (∀ m ∈ I, ‖a m‖ ≤ 1) → (∀ n ∈ J, ‖b n‖ ≤ 1) →
        (∀ k ∈ U.map (signed neg), ‖w k‖ ≤ 1) → ∀ t ∈ Set.Icc (X/2) X,
        ‖blockPhase I J (U.map (signed neg)) a b stop w t‖ ≤
          diagonalBase P N E * sqrt (4*sigma+8*sigma^2) * (K:ℝ)^(1/2:ℝ) +
            frequencyPrice powers (offCoeff (2*P) N X E rho) K := by
  intro K kp U supp uc neg a b w au bu wu t ht
  rw [block_norm_eq_oscillation]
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
  have square := rectangle_square pp np kp xp ht.1 ht.2 I J U aa bb (fun q => stop q.1)
    long odd rc short supp uc bcap card prime sigma0 primeDensity
  let B := (K:ℝ)^2*positiveCost (2*P) N K X +
    inverseCost (2*P) N X*(2*K+4*K*sqrt ((K:ℝ)/N))
  have B0 : 0 ≤ B := by unfold B positiveCost inverseCost; positivity
  have d : E*((P:ℝ)*((K:ℝ)/(4*N)*(4*sigma+8*sigma^2))+rho^2*B) =
      (E*P/(4*(N:ℝ)))*(4*sigma+8*sigma^2)*K + (rho^2)*(E*B) := by ring
  rw [d] at square
  have raw := (sqrt_le_sqrt square)
  rw [sqrt_sq (norm_nonneg _)] at raw
  refine raw.trans ((sqrt_add_upper (by positivity) (by positivity)).trans ?_)
  rw [sqrt_mul (by positivity : 0 ≤ (E*P/(4*(N:ℝ)))*(4*sigma+8*sigma^2)),
    sqrt_mul (by positivity : 0 ≤ E*P/(4*(N:ℝ))),sqrt_mul (sq_nonneg rho),sqrt_sq rho0]
  exact add_le_add (by rw [sqrt_eq_rpow (x:=(K:ℝ))]; rfl) (off_power np kp xp E0 rho0)

private def coefficient (P N : ℕ) (X E rho D s : ℝ) : ℝ :=
  offCoeff (2*P) N X E rho s+if s=1/2 then D else 0

private theorem coefficient_price (P N : ℕ) (X E rho D k : ℝ) :
    frequencyPrice powers (coefficient P N X E rho D) k =
      D*k^(1/2:ℝ)+frequencyPrice powers (offCoeff (2*P) N X E rho) k := by
  unfold coefficient frequencyPrice powers
  rw [sum_insert (by norm_num),sum_insert (by norm_num),sum_singleton]
  norm_num
  ring

/-- Once the equal-frequency cost is uniform in the block size, the
existing generic Fourier transport gives the same three powers. -/
theorem rectangle_price {width center fold P N : ℕ} {X E rho sigma : ℝ}
    (widthTwo : 2 ≤ width) (fp : 0 < fold) (pp : 0 < P) (np : 0 < N) (xp : 0 < X)
    (I J : Finset ℕ) (a b : ℕ → ℂ) (stop : ℕ → ℕ)
    (long : I ⊆ Ico (2*P) (4*P)) (odd : ∀ m ∈ I, Odd m)
    (short : ∀ d ∈ J, N ≤ d ∧ d < 2*N ∧ Odd d)
    (recip : (∑ m ∈ I,1/(m:ℝ)^2) ≤ E) (density : (J.card:ℝ) ≤ rho*N) (rho0 : 0 ≤ rho)
    (prime : ∀ d∈J,d.Prime) (sigma0 : 0 ≤ sigma) (primeDensity : (J.card:ℝ) ≤ sigma*N)
    (au : ∀ m ∈ I,‖a m‖ ≤ 1) (bu : ∀ n ∈ J,‖b n‖ ≤ 1)
    (fits : ∀ m ∈ I,∀ n ∈ J,0 < fold*(m*n) ∧ Odd (fold*(m*n)) ∧ fold*(m*n) ≤ center)
    (tl : X/2 ≤ (center:ℝ)/(2*fold)) (tu : ((center:ℝ)+2*halfRadius width)/(2*fold) ≤ X) :
    let r := (halfRadius width:ℝ)/((2*fold:ℕ):ℝ)
    let M := 2*P
    let Q := (M:ℝ)*N/(2*r)
    let D := diagonalBase P N E * sqrt (4*sigma+8*sigma^2)
    let I₁ := sqrt 2*ImprovedFrequencyBlockPowers.inverseBase M N X E rho
    let I₂ := ImprovedFrequencyBlockPowers.threeQuartersPrice M N X E rho
    let Pos := ScoreSieveFrequencyBoxExperiment.positive M N X E rho
    ‖rectangle width center fold I J a b stop‖ ≤ r*(
      6.27*D*Q^(1/2:ℝ)*min 1 (((11/5:ℝ)*Q)^(3/2:ℝ)) +
      6.27*I₁*Q^(1/2:ℝ)+15.2*I₂*Q^(3/4:ℝ)+24.6*Pos*Q^(5/4:ℝ)) := by
  intro r M Q D I₁ I₂ Pos
  have rp : 0 < r := by
    have p : 0 < halfRadius width := by unfold halfRadius; omega
    dsimp [r]
    positivity
  have qp : 0 < Q := by dsimp [Q,M]; positivity
  have D0 : 0 ≤ D := by unfold D diagonalBase; positivity
  have I10 : 0 ≤ I₁ := by unfold I₁ ImprovedFrequencyBlockPowers.inverseBase; positivity
  have I20 : 0 ≤ I₂ := by unfold I₂ threeQuartersPrice ImprovedFrequencyBlockPowers.inverseBase; positivity
  have P0 : 0 ≤ Pos := by unfold Pos positive; positivity
  let A := coefficient P N X E rho D
  have A0 (s : ℝ) (_ : s ∈ powers) : 0 ≤ A s := by
    unfold A coefficient
    exact add_nonneg (offCoeff_nonneg (2*P) N X E rho rho0 s) (by split_ifs <;> positivity)
  have fa : A (1/2) = D+I₁ := by norm_num [A,coefficient,offCoeff,I₁,M]; ring
  have fb : A (3/4) = I₂ := by norm_num [A,coefficient,offCoeff,I₂,M]
  have fc : A (5/4) = Pos := by norm_num [A,coefficient,offCoeff,Pos,M]
  have eqQ : (M:ℝ)*N/r=2*Q := by dsimp [Q]; ring
  have raw (H : ℕ) (hp : 0 < H) :
      ‖rectangle width center fold I J a b stop‖ ≤
      2*r*frequencyPrice powers A (H-1:ℕ) +
      (128*r/π^2)*∑ s∈powers,A s*(Q^2*(H:ℝ)^s/(H:ℝ)^2)/(1-(2:ℝ)^(s-2)) := by
    have base := MonotoneGateTentPriceAudit.rectangle_bound_at_cutoff (M:=(M:ℝ)) (N:=(N:ℝ))
      widthTwo fp hp powers A A0 rates I J a b stop
      (fun m hm => (show 0 < M by dsimp [M]; omega).trans_le (mem_Ico.mp (long hm)).1)
      (fun d hd => np.trans_le (short d hd).1) au bu fits (by dsimp [M]; positivity) (by exact_mod_cast np)
      (fun m hm => by exact_mod_cast (show m≤2*M by have v := (mem_Ico.mp (long hm)).2; dsimp [M]; omega))
      (fun d hd => by exact_mod_cast (short d hd).2.1.le) tl tu (by
        intro K kp U supp count neg aa bb w ua ub uw t ht
        unfold A
        rw [coefficient_price]
        exact block_test pp np xp I J stop long odd recip short density rho0 prime sigma0 primeDensity
          K kp U supp count neg aa bb w ua ub uw t ht)
    change _ ≤ 2*r*frequencyPrice powers A (H-1:ℕ) +
      (32*r/π^2)*∑ s∈powers,A s*(((M:ℝ)*N/r)^2*(H:ℝ)^s/(H:ℝ)^2)/(1-(2:ℝ)^(s-2)) at base
    rwa [doubleQ _ _ _ _ _ _ eqQ] at base
  let H := ⌈5*Q⌉₊
  have hp : 0 < H := Nat.ceil_pos.mpr (by positivity)
  have uniform := (raw H hp).trans (cutoff_fee qp rp.le powers A A0 rates)
  have small := (raw 1 (by decide)).trans_eq
    (by simpa using (empty_low_fee (Q:=Q) (r:=r) powers A (fun s hs => (rates s hs).1)))
  have uCap : (∑ s∈powers,A s*Q^s*fee s) ≤
      6.27*(D+I₁)*Q^(1/2:ℝ)+15.2*I₂*Q^(3/4:ℝ)+24.6*Pos*Q^(5/4:ℝ) := by
    unfold powers
    rw [sum_insert (by norm_num),sum_insert (by norm_num),sum_singleton,fa,fb,fc]
    have h₁ : fee (1/2) ≤ 6.27 := high_half
    have h₃ : fee (5/4) ≤ 24.6 := high_fiveQuarters
    have one := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (D+I₁)*Q^(1/2:ℝ))
    have two := mul_le_mul_of_nonneg_left ImprovedFrequencyTent.high_threeQuarters (by positivity : 0 ≤ I₂*Q^(3/4:ℝ))
    have three := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ Pos*Q^(5/4:ℝ))
    linarith only [one,two,three]
  have sCap : (∑ s∈powers,A s*Q^2*emptyLowFee s) ≤ Q^2*(20.1*(D+I₁)+26*I₂+34*Pos) := by
    unfold powers
    rw [sum_insert (by norm_num),sum_insert (by norm_num),sum_singleton,fa,fb,fc]
    have h₁ : emptyLowFee (1/2) ≤ 20.1 := low_half
    have h₃ : emptyLowFee (5/4) ≤ 34 := low_fiveQuarters
    have one := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (D+I₁)*Q^2)
    have two := mul_le_mul_of_nonneg_left ImprovedFrequencyTent.low_threeQuarters (by positivity : 0 ≤ I₂*Q^2)
    have three := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ Pos*Q^2)
    linarith only [one,two,three]
  have best := le_min (uniform.trans (mul_le_mul_of_nonneg_left uCap rp.le))
    (small.trans (mul_le_mul_of_nonneg_left sCap rp.le))
  rw [←mul_min_of_nonneg _ _ rp.le] at best
  refine best.trans (mul_le_mul_of_nonneg_left
    ((ImprovedFrequencyTent.mixed_price (add_nonneg D0 I10) I20 P0 qp).trans ?_) rp.le)
  have gain : 6.27*I₁*Q^(1/2:ℝ)*min 1 (((11/5:ℝ)*Q)^(3/2:ℝ)) ≤ 6.27*I₁*Q^(1/2:ℝ) := by
    simpa using mul_le_mul_of_nonneg_left (min_le_left 1 (((11/5:ℝ)*Q)^(3/2:ℝ)))
      (by positivity : 0 ≤ 6.27*I₁*Q^(1/2:ℝ))
  linarith only [gain]

#print axioms rectangle_price

end
end OppermannP2.PrimeSingletonFourier

