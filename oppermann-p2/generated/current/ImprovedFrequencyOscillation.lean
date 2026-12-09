import ImprovedFrequencyDiagonal
import OppermannP2.Analytic.HeadTail.MonotoneGateOscillationAudit
import OppermannP2.Analytic.HeadTail.ScoreSieveFrequencyBoxExperiment

/-! Apply the smaller collision budget to the actual gated oscillation kernel. -/

namespace OppermannP2.ImprovedFrequencyOscillation

open Finset Real
open ScoreSieveFrequencyKernelExperiment (matched correlationBudget)
open ScoreSieveFrequencyBoxExperiment (diagonal)
open MonotoneGateOscillationAudit (oscillation oscillation_bound)

theorem oscillation_box_half_diagonal {M N K : ℕ} {X t E rho : ℝ}
    (mp : 0 < M) (np : 0 < N) (xp : 0 < X) (tl : X/2 ≤ t) (tu : t ≤ X)
    (I J U : Finset ℕ) (a : ℕ → ℂ) (b : (ℕ × ℕ) → ℂ) (stop : ℕ × ℕ → ℕ)
    (long : I ⊆ Ico M (2*M)) (recip : (∑ m ∈ I, ‖a m/(m:ℂ)‖^2) ≤ E)
    (short : ∀ d ∈ J, N ≤ d ∧ d < 2*N ∧ Odd d)
    (freq : ∀ k ∈ U, 0 < k ∧ k < 2*K) (cardU : U.card ≤ K)
    (coeff : ∀ q ∈ J ×ˢ U, ‖b q‖ ≤ 1/(N:ℝ))
    (cardJ : (J.card:ℝ) ≤ rho*N) (rho0 : 0 ≤ rho) :
    ‖oscillation I (J ×ˢ U) a b stop t‖ ≤
      diagonal M N E / 2 * sqrt K + rho*K*sqrt (E*correlationBudget M N K X) := by
  let D := (K:ℝ)*N*(8+log N)/4
  have shrunk : (matched (J ×ˢ U):ℝ) ≤ D :=
    ImprovedFrequencyDiagonal.box_matches_quarter J U np short
      (fun k hk => (freq k hk).1) (fun k hk => (freq k hk).2) cardU
  have box_card : ((J ×ˢ U).card:ℝ) ≤ rho*N*K := by
    rw [card_product,Nat.cast_mul]
    exact mul_le_mul cardJ (by exact_mod_cast cardU) (Nat.cast_nonneg _) (by positivity)
  have support (q) (hq : q ∈ J ×ˢ U) : N ≤ q.1 ∧ q.1 < 2*N ∧ q.2 < 2*K := by
    obtain ⟨hj,hu⟩ := mem_product.mp hq
    exact ⟨(short _ hj).1,(short _ hj).2.1,(freq _ hu).2⟩
  have source := oscillation_bound mp np xp tl tu I (J ×ˢ U) a b stop long recip support
    coeff shrunk box_card rho0
  have nr : (0:ℝ) < N := by exact_mod_cast np
  have E0 := (sum_nonneg fun m _ => sq_nonneg ‖a m/(m:ℂ)‖).trans recip
  have C0 : 0 ≤ 4+log (N:ℝ)/2 := by
    have nn : (1:ℝ) ≤ N := by exact_mod_cast np
    linarith only [log_nonneg nn]
  let Q := E*(M:ℝ)*2*(4+log (N:ℝ)/2)/N
  have Q0 : 0 ≤ Q := by unfold Q; positivity
  have identity : E*M*D/(N:ℝ)^2 = (Q*K)/4 := by
    unfold D Q
    field_simp
    ring
  refine source.trans_eq ?_
  rw [identity, sqrt_div (mul_nonneg Q0 (Nat.cast_nonneg K)), sqrt_mul Q0,
    show sqrt (4:ℝ) = 2 by norm_num, diagonal]
  change sqrt Q*sqrt K/2+_ = sqrt Q/2*sqrt K+_
  ring

#print axioms oscillation_box_half_diagonal

end OppermannP2.ImprovedFrequencyOscillation
