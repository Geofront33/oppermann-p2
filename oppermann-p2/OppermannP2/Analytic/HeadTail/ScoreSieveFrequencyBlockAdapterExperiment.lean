import OppermannP2.Analytic.HeadTail.ScoreSieveFrequencyRectangleExperiment
import OppermannP2.Analytic.HeadTail.ScoreSieveFrequencyKernelExperiment

/-! Exact connection between one-sign Fourier queries and the
natural-number frequency-pair count. -/

namespace OppermannP2.ScoreSieveFrequencyBlockAdapterExperiment

open Finset Real LegendreP2.Bilinear
open ScoreSieveBlockFourierExperiment ScoreSieveFrequencyKernelExperiment
open ScoreSieveFrequencyRectangleExperiment
open scoped ComplexConjugate

private theorem positive_phase (m n k : ℕ) (t : ℝ) :
    (k:ℝ)*(t/((m*n:ℕ):ℝ)) = (t*((k:ℝ)/n))/m := by
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

private theorem phase_neg (t : ℝ) : phase (-t) = conj (phase t) := by
  simpa [phase] using (phase_difference 0 t).symm

/-- The two signs share the same arithmetic bound. The negative block
uses the conjugated coefficients, so its diagonal count is unchanged. -/
theorem block_norm_eq_oscillation (I J U : Finset ℕ) (a b : ℕ→ℂ) (w : ℤ→ℂ) (t : ℝ)
    (neg : Bool) :
    ‖blockPhase I J (U.map (signed neg)) a b w t‖ =
      ‖oscillation I (J×ˢU) (fun m=>if neg then conj (a m) else a m)
        (fun q=>if neg then conj (b q.1/(q.1:ℂ)*w (signed neg q.2)) else b q.1/(q.1:ℂ)*w (signed neg q.2)) t‖ := by
  cases neg
  · unfold blockPhase ScoreSieveFrequencyKernelExperiment.oscillation
    simp only [Bool.false_eq_true,ite_false,signed_pos]
    apply congrArg norm
    apply sum_congr rfl
    intro m hm
    rw [sum_product,mul_sum]
    simp only [sum_map]
    apply sum_congr rfl
    intro n hn
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    simp only [signed_pos,Int.cast_natCast,positive_phase]
    ring
  · apply Eq.trans _ (Complex.norm_conj _)
    apply congrArg norm
    unfold blockPhase ScoreSieveFrequencyKernelExperiment.oscillation
    simp only [ite_true,map_sum,map_mul,Complex.conj_conj]
    apply sum_congr rfl
    intro m hm
    rw [sum_product,mul_sum]
    simp only [sum_map]
    apply sum_congr rfl
    intro n hn
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    simp only [signed_neg,Int.cast_neg,Int.cast_natCast,neg_mul,phase_neg,positive_phase]
    simp only [div_eq_mul_inv,map_mul,map_inv₀,Complex.conj_natCast,Complex.conj_conj]
    ring

#print axioms block_norm_eq_oscillation

end OppermannP2.ScoreSieveFrequencyBlockAdapterExperiment
