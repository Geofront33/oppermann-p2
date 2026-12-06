import LegendreP2.Bilinear
import Batteries.Tactic.OpenPrivate
import OppermannP2.Analytic.HeadTail.ScoreSieveOddReciprocalMomentExperiment

/-! Simultaneous-frequency Cauchy for the odd triangular window.
The comparison masks will be applied after bounding this core. -/

namespace OppermannP2.ScoreSieveFrequencyCauchyExperiment

open Finset LegendreP2.Bilinear
open scoped BigOperators ComplexConjugate
open private sum_cauchy from LegendreP2.Bilinear

/-- A combined block of frequencies shares one Cauchy expansion on the
long integer axis. The expansion handles arbitrary complex coefficients. -/
theorem frequency_cauchy {ι : Type*} (I U : Finset ℕ) (J : Finset ι)
    (subset : I ⊆ U) (a : ℕ → ℂ) (b : ι → ℂ) (z : ι → ℝ) :
    ‖∑ m ∈ I, a m * ∑ j ∈ J,b j*phase (z j/m)‖^2 ≤
      (∑ m ∈ I,‖a m‖^2)*∑ j ∈ J,∑ k ∈ J,
        ‖b j‖*‖b k‖ * ‖∑ m ∈ U,phase ((z j-z k)/m)‖ := by
  let v (m : ℕ) (j : ι) := b j*phase (z j/m)
  have sum_nonneg : 0 ≤ ∑ m ∈ I,‖a m‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have extend : (∑ m ∈ I,‖∑ j ∈ J,v m j‖^2) ≤ ∑ m ∈ U,‖∑ j ∈ J,v m j‖^2 :=
    sum_le_sum_of_subset_of_nonneg subset fun _ _ _ => sq_nonneg _
  have phase_pair (m : ℕ) (j k : ι) :
      v m j*conj (v m k) = (b j*conj (b k))*phase ((z j-z k)/m) := by
    unfold v
    simp only [map_mul]
    calc
      _ = (b j*conj (b k))*(phase (z j/m)*conj (phase (z k/m))) := by ring
      _ = _ := by rw [phase_difference,sub_div]
  have corr (j k : ι) :
      (∑ m ∈ U,(v m j*conj (v m k)).re) ≤
        ‖b j‖*‖b k‖ * ‖∑ m ∈ U,phase ((z j-z k)/m)‖ := by
    simp only [phase_pair,←Complex.re_sum,←mul_sum]
    exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul,norm_mul,Complex.norm_conj])
  have corr_sum : (∑ m ∈ U,‖∑ j ∈ J,v m j‖^2) ≤
      ∑ j ∈ J,∑ k ∈ J,‖b j‖*‖b k‖ * ‖∑ m ∈ U,phase ((z j-z k)/m)‖ := by
    simp_rw [complex_sq_sum]
    rw [Finset.sum_comm]
    have interchange (j : ι) : (∑ m ∈ U, ∑ k ∈ J,(v m j*conj (v m k)).re) =
        ∑ k ∈ J, ∑ m ∈ U,(v m j*conj (v m k)).re := Finset.sum_comm
    simp_rw [interchange]
    exact sum_le_sum fun j _ => sum_le_sum fun k _ => corr j k
  apply (sum_cauchy I a (fun m => ∑ j ∈ J,v m j)).trans
  exact mul_le_mul_of_nonneg_left (extend.trans corr_sum) sum_nonneg

/-- On an odd box the coefficient `a m / m` contributes only `1/(4M)`
to the square of the norm. This is the constant used in the scalar. -/
theorem odd_frequency_cauchy {ι : Type*} (I : Finset ℕ) (J : Finset ι) {M : ℕ}
    (mp : 0 < M) (even : Even M)
    (support : ∀ m ∈ I,M ≤ m ∧ m < 2*M ∧ Odd m)
    (a : ℕ → ℂ) (aCap : ∀ m ∈ I,‖a m‖ ≤ 1) (b : ι → ℂ) (z : ι → ℝ) :
    ‖∑ m ∈ I, (a m/(m:ℂ)) * ∑ j ∈ J,b j*phase (z j/m)‖^2 ≤
      (1/(4*(M:ℝ)))*∑ j ∈ J,∑ k ∈ J,
        ‖b j‖*‖b k‖ * ‖∑ m ∈ Ico M (2*M),phase ((z j-z k)/m)‖ := by
  have subset : I ⊆ Ico M (2*M) := fun m hm => mem_Ico.mpr ⟨(support m hm).1,(support m hm).2.1⟩
  have normsum : (∑ m ∈ I, ‖a m/(m:ℂ)‖^2) ≤ 1/(4*(M:ℝ)) := by
    apply LE.le.trans _ (ScoreSieveOddReciprocalMomentExperiment.odd_square_reciprocal_sum I mp even support)
    apply sum_le_sum
    intro m hm
    rw [norm_div,Complex.norm_natCast,div_pow]
    exact div_le_div_of_nonneg_right (by simpa using pow_le_pow_left₀ (norm_nonneg _) (aCap m hm) 2)
      (sq_nonneg _)
  have cap := frequency_cauchy I (Ico M (2*M)) J subset (fun m => a m/(m:ℂ)) b z
  apply cap.trans
  apply mul_le_mul_of_nonneg_right normsum
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity

#print axioms frequency_cauchy
#print axioms odd_frequency_cauchy

end OppermannP2.ScoreSieveFrequencyCauchyExperiment
