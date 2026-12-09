import CompleteSincCauchy
import CompleteSincSeries
import SincFrequencyTail

/-! Truncate the actual odd discrepancy only once. The same finite
Fourier sum enters the full Cauchy proof and the absolute tail bound. -/

namespace OppermannP2.CompleteSincCorrelation

open Finset Real LegendreP2.Bilinear
open SincFourthGcdBudget (gcdMoment gcd_moment_physical)
open private half_tent_mode_norm from SincFrequencyTail
open scoped ComplexConjugate

noncomputable section

private theorem sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : sqrt (a+b) ≤ sqrt a+sqrt b := by
  apply (sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  nlinarith only [sq_sqrt ha,sq_sqrt hb,mul_nonneg (sqrt_nonneg a) (sqrt_nonneg b)]

theorem gated_truncated_bound_of_moment {P : ℕ} {t r L B E O : ℝ}
    (I S : Finset ℕ) (F : Finset ℤ) (a b : ℕ → ℂ) (stop : ℕ → ℕ)
    (rp : 0 < r) (lp : 0 < L) (B0 : 0 ≤ B) (threshold : (8*(P:ℝ)/r*L)^3 ≤ 30)
    (long : I ⊆ Ico P (2*P)) (short : ∀ d ∈ S, 0 < d)
    (nonzero : ∀ k ∈ F, k ≠ 0) (moment : gcdMoment S L ≤ B)
    (energy : (∑ j ∈ I, ‖a j/(oddCoordinate j:ℂ)‖^2) ≤ E) (coeff : ∀ d ∈ S, ‖b d‖ ≤ 1)
    (off : offCovariance P t r S F (fun q => stop q.1) ≤ O) :
    let D := (2*(P:ℝ))^2/r*B
    ‖∑ k ∈ F, ((r/2:ℝ):ℂ)*gatedMode t r I S a b stop k‖ ≤ r*(sqrt (E*D)/2 + sqrt (E*O)/2) := by
  intro D
  let c (q : TaggedFrequency) := b q.1/(q.1:ℂ)*conj (phase ((q.2:ℝ)/2))
  have coeffBound (q : TaggedFrequency) (hq : q ∈ S ×ˢ F) : ‖c q‖ ≤ 1/(q.1:ℝ) := by
    unfold c
    rw [norm_mul,Complex.norm_conj,phase_norm,mul_one,norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (coeff _ (mem_product.mp hq).1) (Nat.cast_nonneg _)
  have diag := diagonal_bound_of_moment (t:=t) P S F (fun q => stop q.1)
    rp lp B0 threshold short nonzero moment
  have bound := truncated_square_of_diagonal I S F (fun q => stop q.1)
    (fun j => a j/(oddCoordinate j:ℂ)) c long short energy coeffBound diag off
  have E0 := (sum_nonneg fun j _ => sq_nonneg ‖a j/(oddCoordinate j:ℂ)‖).trans energy
  have D0 : 0 ≤ D := by unfold D; positivity
  have O0 : 0 ≤ O := (sum_nonneg fun _ _ => sum_nonneg fun _ _ => div_nonneg (norm_nonneg _) (by positivity)).trans off
  have root := le_of_sq_le_sq (bound.trans_eq (sq_sqrt (mul_nonneg E0 (add_nonneg D0 O0))).symm) (sqrt_nonneg _)
  rw [←mul_sum,sum_gated_modes,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < r/2)]
  calc
    _ ≤ (r/2)*sqrt (E*(D+O)) := mul_le_mul_of_nonneg_left root (by positivity)
    _ ≤ (r/2)*(sqrt (E*D)+sqrt (E*O)) := by
      rw [mul_add E D O]
      exact mul_le_mul_of_nonneg_left (sqrt_add_le (mul_nonneg E0 D0) (mul_nonneg E0 O0)) (by positivity)
    _ = _ := by ring

theorem gated_truncated_bound {P N : ℕ} {t r L Q E O : ℝ}
    (I S : Finset ℕ) (F : Finset ℤ) (a b : ℕ → ℂ) (stop : ℕ → ℕ)
    (rp : 0 < r) (size : 2 ≤ N) (even : Even N) (hL : 512 ≤ L) (qp : 0 < Q)
    (threshold : (8*(P:ℝ)/r*L)^3 ≤ 30) (physical : (N:ℝ)/L = 4/(30:ℝ)^(1/3:ℝ)*Q)
    (long : I ⊆ Ico P (2*P)) (short : ∀ d ∈ S, N ≤ d ∧ d < 2*N ∧ Odd d)
    (nonzero : ∀ k ∈ F, k ≠ 0)
    (energy : (∑ j ∈ I, ‖a j/(oddCoordinate j:ℂ)‖^2) ≤ E) (coeff : ∀ d ∈ S, ‖b d‖ ≤ 1)
    (off : offCovariance P t r S F (fun q => stop q.1) ≤ O) :
    let D := (2*(P:ℝ))^2/r*min (2.8*Q^3) (0.55+0.061*min (log N) (max 0 (log Q)))
    ‖∑ k ∈ F, ((r/2:ℝ):ℂ)*gatedMode t r I S a b stop k‖ ≤ r*(sqrt (E*D)/2 + sqrt (E*O)/2) := by
  have ln : 0 ≤ log (N:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have inner : 0 ≤ min (log (N:ℝ)) (max 0 (log Q)) := le_min ln (le_max_left _ _)
  exact gated_truncated_bound_of_moment I S F a b stop rp (by linarith only [hL])
    (le_min (by positivity) (by linarith only [inner])) threshold long
    (fun d hd => by have := (short d hd).1; omega) nonzero
    (gcd_moment_physical S size even hL qp physical short) energy coeff off

theorem gated_tail {width A K : ℕ} (wide : 2 ≤ width) (kp : 0 < K)
    (I S : Finset ℕ) (a b : ℕ → ℂ) (stop : ℕ → ℕ)
    (short : ∀ d ∈ S, 0 < d ∧ Odd d) (fits : ∀ j ∈ I, ∀ d ∈ S, (2*j+1)*d ≤ A)
    (aw : ∀ j ∈ I, ‖a j‖ ≤ 1) (bw : ∀ d ∈ S, ‖b d‖ ≤ 1) :
    let r := halfRadius width
    let t := ((A:ℝ)+r)/2
    ‖gatedDiscrepancy width A I S a b stop -
      ∑ k ∈ (Icc (-(K:ℤ)) (K:ℤ)), ((r:ℝ)/2:ℝ)*gatedMode t r I S a b stop k‖ ≤
        4*(∑ j ∈ I, oddCoordinate j)*(∑ d ∈ S, (d:ℝ))/(π^2*(r:ℝ)*(K:ℝ)) := by
  intro r t
  have rp : 0 < r := by unfold r halfRadius; omega
  let B := 2/(π^2*(r:ℝ))*(∑ j ∈ I, oddCoordinate j)*(∑ d ∈ S, (d:ℝ))
  have B0 : 0 ≤ B := by unfold B oddCoordinate; positivity
  rw [SincFrequencyTail.hasSum_sub_truncation (gated_series wide I S a b stop short fits) K]
  refine (SincFrequencyTail.norm_tail kp B0 _ (fun k _ => ?_)).trans_eq ?_
  · rw [gated_mode_as_original rp A I S a b stop (fun d hd => (short d hd).1) k]
    let c := 2/(π^2*(r:ℝ))/(k.natAbs:ℝ)^2
    have c0 : 0 ≤ c := by unfold c; positivity
    calc
      _ ≤ ∑ j ∈ I, ∑ d ∈ S, oddCoordinate j*(d:ℝ)*c := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_))
        by_cases active : j < stop d
        · simp only [ite_eq_left active,norm_mul,Complex.norm_conj,phase_norm,one_mul]
          have pt := half_tent_mode_norm (n:=r) (d:=2*((2*j+1)*d)) (c:=(A:ℝ)+r) (k:=k)
          have normUnit : ‖a j‖*‖b d‖ ≤ 1 := by
            simpa only [one_mul] using mul_le_mul (aw j hj) (bw d hd) (norm_nonneg _) zero_le_one
          exact ((mul_le_of_le_one_left (norm_nonneg _) normUnit).trans pt).trans_eq (by
            unfold oddCoordinate c
            push_cast
            ring)
        · simp only [ite_eq_right active,norm_zero]
          unfold oddCoordinate
          positivity
      _ = ∑ j ∈ I, (∑ d ∈ S, (d:ℝ))*(oddCoordinate j*c) := by
        apply sum_congr rfl
        intro j _
        rw [sum_mul]
        apply sum_congr rfl
        intro d _
        ring
      _ = B/(k.natAbs:ℝ)^2 := by
        rw [←mul_sum,←sum_mul]
        unfold B c
        ring
  · unfold B
    ring

#print axioms gated_truncated_bound
#print axioms gated_truncated_bound_of_moment
#print axioms gated_tail

end
end OppermannP2.CompleteSincCorrelation
