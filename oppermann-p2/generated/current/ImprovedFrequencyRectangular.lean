import ImprovedFrequencyDiagonal
import DeterminantCorrelation
import OppermannP2.Analytic.HeadTail.MonotoneGateOscillationAudit
import OppermannP2.Analytic.HeadTail.ScoreSieveFrequencyBoxExperiment
import Batteries.Tactic.OpenPrivate

/-! The original gated rectangular sum with both smaller frequency budgets. -/

namespace OppermannP2.ImprovedFrequencyRectangular

open Finset Real
open MonotoneGateOscillationAudit (oscillation)
open MonotoneGateReciprocalAudit (cutSum zero_cut_norm)
open MonotoneGateCauchyAudit (phase_gate_cauchy)
open ScoreSieveFrequencyKernelExperiment (matched)
open ScoreSieveFrequencyBoxExperiment (diagonal)
open DeterminantCorrelation (positiveCost inverseCost correlation_block_determinants)
open private sqrt_add_upper from OppermannP2.Analytic.HeadTail.ScoreSieveFrequencyKernelExperiment

noncomputable section

theorem oscillation_box {M N K : ℕ} {X t E rho : ℝ}
    (mp : 0 < M) (np : 0 < N) (xp : 0 < X) (tl : X/2 ≤ t) (tu : t ≤ X)
    (I J U : Finset ℕ) (a : ℕ → ℂ) (b : (ℕ × ℕ) → ℂ) (stop : ℕ × ℕ → ℕ)
    (long : I ⊆ Ico M (2*M)) (recip : (∑ m ∈ I, ‖a m/(m:ℂ)‖^2) ≤ E)
    (short : ∀ d ∈ J, N ≤ d ∧ d < 2*N ∧ Odd d)
    (freq : ∀ k ∈ U, 0 < k ∧ k < 2*K) (cardU : U.card ≤ K)
    (coeff : ∀ q ∈ J ×ˢ U, ‖b q‖ ≤ 1/(N:ℝ))
    (cardJ : (J.card:ℝ) ≤ rho*N) (rho0 : 0 ≤ rho) :
    ‖oscillation I (J ×ˢ U) a b stop t‖ ≤
      diagonal M N E / 2 * sqrt K +
      rho*sqrt (E*((K:ℝ)^2*positiveCost M N K X + inverseCost M N X*(2*K+4*K*sqrt ((K:ℝ)/N)))) := by
  let S := J ×ˢ U
  let D := (K:ℝ)*N*(8+log N)/4
  let B := (K:ℝ)^2*positiveCost M N K X + inverseCost M N X*(2*K+4*K*sqrt ((K:ℝ)/N))
  let z (q : ℕ × ℕ) := t*((q.2:ℝ)/q.1)
  let endpoint (q v : ℕ × ℕ) := min (2*M) (min (stop q) (stop v))
  let A (q v : ℕ × ℕ) := ‖cutSum M (endpoint q v) (z q-z v)‖
  let exactFrequency (q v : ℕ × ℕ) := q.2*v.1=v.2*q.1
  have diff (q v : ℕ × ℕ) : z q-z v = t*((q.2:ℝ)/q.1-(v.2:ℝ)/v.1) := by unfold z; ring
  have n0 : (0:ℝ) < N := by exact_mod_cast np
  have E0 := (sum_nonneg fun m _ => sq_nonneg ‖a m/(m:ℂ)‖).trans recip
  have B0 : 0 ≤ B := by unfold B positiveCost inverseCost; positivity
  have matchCap : (matched S:ℝ) ≤ D :=
    ImprovedFrequencyDiagonal.box_matches_quarter J U np short
      (fun j hj => (freq j hj).1) (fun j hj => (freq j hj).2) cardU
  have diagonal_sum :
      (∑ q ∈ S, ∑ v ∈ S, if exactFrequency q v then A q v else 0) ≤ (M:ℝ)*D := by
    calc
      _ ≤ ∑ q ∈ S, ∑ v ∈ S, if exactFrequency q v then (M:ℝ) else 0 := by
        apply sum_le_sum
        intro q hq
        apply sum_le_sum
        intro v hv
        split_ifs with eq
        · have q0 : (0:ℝ) < q.1 := by exact_mod_cast np.trans_le (short _ (mem_product.mp hq).1).1
          have v0 : (0:ℝ) < v.1 := by exact_mod_cast np.trans_le (short _ (mem_product.mp hv).1).1
          have er : (q.2:ℝ)*(v.1:ℝ) = (v.2:ℝ)*(q.1:ℝ) := by exact_mod_cast eq
          have frac : (q.2:ℝ)/q.1 = (v.2:ℝ)/v.1 :=
            (div_eq_div_iff q0.ne' v0.ne').mpr er
          unfold A
          rw [diff,frac,sub_self,mul_zero]
          exact zero_cut_norm (min_le_left _ _)
        · exact le_rfl
      _ = ∑ w ∈ S ×ˢ S, if exactFrequency w.1 w.2 then (M:ℝ) else 0 :=
        (sum_product S S (fun w => if exactFrequency w.1 w.2 then (M:ℝ) else 0)).symm
      _ = (matched S:ℝ)*M := by
        simp only [exactFrequency,matched,← sum_filter,sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_comm (D:ℝ) (M:ℝ) ▸ mul_le_mul_of_nonneg_right matchCap (Nat.cast_nonneg M)
  have off_sum :
      (∑ q ∈ S, ∑ v ∈ S, if ¬exactFrequency q v then A q v else 0) ≤
        (J.card:ℝ)^2*B := by
    have rearrange :
        (∑ q ∈ S, ∑ v ∈ S, if ¬exactFrequency q v then A q v else 0) =
        ∑ d₁ ∈ J, ∑ d₂ ∈ J, ∑ k₁ ∈ U, ∑ k₂ ∈ U.filter (fun k₂ => k₁*d₂ ≠ k₂*d₁),
          A (d₁,k₁) (d₂,k₂) := by
      simp_rw [S,sum_product,sum_filter,exactFrequency]
      apply sum_congr rfl
      intro d₁ _
      exact sum_comm
    rw [rearrange]
    have pair (d₁) (h₁ : d₁ ∈ J) (d₂) (h₂ : d₂ ∈ J) :
        (∑ k₁ ∈ U, ∑ k₂ ∈ U.filter (fun k₂ => k₁*d₂ ≠ k₂*d₁), A (d₁,k₁) (d₂,k₂)) ≤ B := by
      simp_rw [A,diff]
      exact correlation_block_determinants mp np xp tl tu (short d₁ h₁).1 (short d₁ h₁).2.1
        (short d₂ h₂).1 (short d₂ h₂).2.1 U (fun k hk => (freq k hk).2) cardU
        (fun k₁ k₂ => endpoint (d₁,k₁) (d₂,k₂)) (fun _ _ => min_le_left _ _)
    refine (sum_le_sum fun d₁ h₁ => sum_le_sum fun d₂ h₂ => pair d₁ h₁ d₂ h₂).trans_eq ?_
    simp only [sum_const,nsmul_eq_mul]
    ring
  have square : ‖oscillation I S a b stop t‖^2 ≤ E*((M:ℝ)*D/(N:ℝ)^2+rho^2*B) := by
    have cauchy := phase_gate_cauchy I S long (fun m => a m/(m:ℂ)) b stop z
    change ‖oscillation I S a b stop t‖^2 ≤
      (∑ m ∈ I, ‖a m/(m:ℂ)‖^2)*(∑ q ∈ S, ∑ v ∈ S, ‖b q‖*‖b v‖*A q v) at cauchy
    refine cauchy.trans (mul_le_mul recip ?_ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold A; positivity) E0)
    have norm_bound (q) (hq : q ∈ S) (v) (hv : v ∈ S) : ‖b q‖*‖b v‖*A q v ≤
        (1/(N:ℝ)^2)*((if exactFrequency q v then A q v else 0) +
          (if ¬exactFrequency q v then A q v else 0)) := by
      have weights : ‖b q‖*‖b v‖ ≤ 1/(N:ℝ)^2 :=
        (mul_le_mul (coeff q hq) (coeff v hv) (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have bound := mul_le_mul_of_nonneg_right weights (show 0 ≤ A q v by unfold A; positivity)
      by_cases h : exactFrequency q v <;> simpa [h] using bound
    refine (sum_le_sum fun q hq => sum_le_sum fun v hv => norm_bound q hq v hv).trans ?_
    simp_rw [← mul_sum,sum_add_distrib]
    have cap := mul_le_mul_of_nonneg_left (add_le_add diagonal_sum off_sum) (show 0 ≤ 1/(N:ℝ)^2 by positivity)
    refine cap.trans ?_
    have density := pow_le_pow_left₀ (Nat.cast_nonneg _) cardJ 2
    have bound := mul_le_mul_of_nonneg_right density B0
    calc
      _ ≤ (1/(N:ℝ)^2)*(M*D+(rho*N)^2*B) := by gcongr
      _ = _ := by field_simp
  have C0 : 0 ≤ 4+log (N:ℝ)/2 := by
    have nn : (1:ℝ) ≤ N := by exact_mod_cast np
    linarith only [log_nonneg nn]
  let Q := E*(M:ℝ)*2*(4+log (N:ℝ)/2)/N
  have Q0 : 0 ≤ Q := by unfold Q; positivity
  have identity : E*((M:ℝ)*D/(N:ℝ)^2+rho^2*B) = (Q*K)/4+rho^2*(E*B) := by
    unfold D Q
    field_simp
    ring
  rw [identity] at square
  have bound := sqrt_le_sqrt square
  rw [sqrt_sq (norm_nonneg _)] at bound
  refine bound.trans ((sqrt_add_upper (by positivity) (by positivity)).trans_eq ?_)
  rw [sqrt_div (mul_nonneg Q0 (Nat.cast_nonneg K)), sqrt_mul Q0,show sqrt (4:ℝ) = 2 by norm_num,
    sqrt_mul (sq_nonneg rho),sqrt_sq rho0,diagonal]
  change sqrt Q*sqrt K/2+rho*sqrt (E*B) = sqrt Q/2*sqrt K+rho*sqrt (E*B)
  ring

#print axioms oscillation_box

end
end OppermannP2.ImprovedFrequencyRectangular
