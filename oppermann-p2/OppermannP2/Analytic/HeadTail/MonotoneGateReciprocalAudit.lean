import OppermannP2.Analytic.HeadTail.MonotoneGateCauchyAudit
import OppermannP2.Analytic.HeadTail.ScoreSieveFrequencyGapExperiment

/-! Truncating the long reciprocal interval does not change the dyadic
second-difference constants. -/

namespace OppermannP2.MonotoneGateReciprocalAudit

open Finset Real LegendreP2.Bilinear ScoreSieveFrequencyGapExperiment
open scoped ComplexConjugate
open private reciprocal_second_difference from LegendreP2.Bilinear

theorem reciprocal_cut {M T : ℕ} (hM : 0 < M) (hT : T ≤ 2*M)
    {C : ℝ} (hC : 0 < C) :
    ‖∑ m ∈ Ico M T, phase (C/m)‖ ≤ 32*Real.sqrt (C/M) + 16*M/Real.sqrt (C/M) := by
  by_cases ht : ¬ M ≤ T
  · have empty : Ico M T = ∅ := by
      ext i
      simp only [mem_Ico, notMem_empty, iff_false]
      omega
    rw [empty, sum_empty, norm_zero]
    positivity
  have ht : M ≤ T := not_not.mp ht
  let lam := C / (4*(M:ℝ)^3)
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  have hl : 0 < lam := by dsimp [lam]; positivity
  have hdiff (n : ℕ) (hn : M-1 < n) (hn' : n < T-1) :
      lam ≤ ((C/(↑(n+1+1):ℝ) - C/(↑(n+1):ℝ)) - (C/(↑(n+1):ℝ) - C/n)) ∧
      ((C/(↑(n+1+1):ℝ) - C/(↑(n+1):ℝ)) - (C/(↑(n+1):ℝ) - C/n)) ≤ 8*lam := by
    have hmn : (M:ℝ) ≤ n := by exact_mod_cast (show M ≤ n by omega)
    have hn2 : (n:ℝ)+2 ≤ 2*M := by exact_mod_cast (show n+2 ≤ 2*M by omega)
    have hn0 := hm.trans_le hmn
    push_cast
    rw [reciprocal_second_difference hn0]
    have hmax : (n:ℝ)*((n:ℝ)+1)*((n:ℝ)+2) ≤ (2*M:ℝ)^3 := by
      calc
        _ ≤ (2*M:ℝ) * (2*M) * (2*M) := by gcongr <;> linarith
        _ = _ := by ring
    have hmin : (M:ℝ)^3 ≤ (n:ℝ)*(n+1)*(n+2) := by
      calc
        _ = (M:ℝ)*M*M := by ring
        _ ≤ _ := by gcongr <;> linarith
    constructor
    · unfold lam
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hmax hC.le]
    · unfold lam
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hmin hC.le]
  have h := Salt.ExpSum.vdC_second_derivative (f := fun n => C / (n:ℝ))
    (a := M-1) (b := T-1) (c := 8) (by omega) hl (by norm_num)
    (fun n hn hn' => (hdiff n hn hn').1) (fun n hn hn' => (hdiff n hn hn').2)
  have hset : Finset.Ioc (M-1) (T-1) = Finset.Ico M T := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  rw [hset] at h
  have hlen : (↑(T-1):ℝ) - (↑(M-1):ℝ) ≤ M := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    have htR : (T:ℝ) ≤ 2*M := by exact_mod_cast hT
    push_cast
    linarith only [htR]
  have coarse : ‖∑ m ∈ Ico M T, phase (C/m)‖ ≤ 8 * (8*(M:ℝ)*Real.sqrt lam + 1/Real.sqrt lam) := by
    refine h.trans ?_
    gcongr
  let z := Real.sqrt (C/(M:ℝ))
  have hz : 0 < z := Real.sqrt_pos.mpr (div_pos hC hm)
  have hzsq : z^2 = C/M := Real.sq_sqrt (div_pos hC hm).le
  have hsq : (z/(2*(M:ℝ)))^2 = lam := by
    rw [div_pow, hzsq]; unfold lam; field_simp; ring
  have hsqrt : Real.sqrt lam = z/(2*(M:ℝ)) := by
    rw [← hsq, Real.sqrt_sq (by positivity)]
  apply coarse.trans
  rw [hsqrt]
  change 8*(8*(M:ℝ)*(z/(2*M))+1/(z/(2*M))) ≤ 32*z+16*M/z
  apply le_of_eq
  field_simp
  ring

noncomputable section

def cutSum (M T : ℕ) (C : ℝ) : ℂ := ∑ m ∈ Ico M T, phase (C/m)

theorem zero_cut_norm {M T : ℕ} (ht : T ≤ 2*M) : ‖cutSum M T 0‖ ≤ M := by
  have len : T-M ≤ M := by omega
  simpa [cutSum, phase, Nat.card_Ico] using (show (T-M:ℕ) ≤ M from len)

private theorem phase_abs_norm (M T : ℕ) (C : ℝ) : ‖cutSum M T C‖ = ‖cutSum M T |C|‖ := by
  by_cases cp : 0 ≤ C
  · rw [abs_of_nonneg cp]
  · rw [abs_of_neg (lt_of_not_ge cp)]
    have even : cutSum M T (-C) = conj (cutSum M T C) := by
      unfold cutSum
      rw [map_sum]
      apply sum_congr rfl
      intro i _
      rw [neg_div]
      simpa [phase] using (phase_difference 0 (C/(i:ℝ))).symm
    rw [even,Complex.norm_conj]

/-- The two raw reciprocal terms for the simultaneous-frequency estimate.
The secondary term has linear frequency growth after taking Cauchy. -/
theorem correlation_cut {M T N K n₁ n₂ h₁ h₂ : ℕ} {X t : ℝ}
    (mp : 0 < M) (ht : T ≤ 2*M) (np : 0 < N) (xp : 0 < X) (tl : X/2 ≤ t) (tu : t ≤ X)
    (n₁l : N ≤ n₁) (n₁u : n₁ < 2*N) (n₂l : N ≤ n₂) (n₂u : n₂ < 2*N)
    (h₁u : h₁ < 2*K) (h₂u : h₂ < 2*K) (neq : h₁*n₂ ≠ h₂*n₁) :
    ‖cutSum M T (t*((h₁:ℝ)/n₁-(h₂:ℝ)/n₂))‖ ≤
      32*sqrt (2*K*X/(M*N)) + 16*M*sqrt (8*M*(N:ℝ)^2/X) := by
  obtain ⟨lo,hi⟩ := frequency_gap_bounds np xp tl tu n₁l n₁u n₂l n₂u h₁u h₂u neq
  let C := |t*((h₁:ℝ)/n₁-(h₂:ℝ)/n₂)|
  have cp : 0 < C := (by positivity : 0 < X/(8*(N:ℝ)^2)).trans_le lo
  rw [phase_abs_norm]
  refine (reciprocal_cut mp ht cp).trans ?_
  change 32*sqrt (C/M)+16*M/sqrt (C/M) ≤ _
  have h₁ := sqrt_le_sqrt (div_le_div_of_nonneg_right hi (Nat.cast_nonneg M))
  rw [div_div, mul_comm (N:ℝ) M] at h₁
  have h₂ := sqrt_le_sqrt (div_le_div_of_nonneg_right lo (Nat.cast_nonneg M))
  rw [div_div] at h₂
  apply add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num))
  have l0 : 0 < sqrt (X/(8*(N:ℝ)^2*M)) := sqrt_pos.mpr (by positivity)
  have h := div_le_div_of_nonneg_left (show 0 ≤ (16:ℝ)*M by positivity) l0 h₂
  refine h.trans_eq ?_
  rw [sqrt_div xp.le]
  calc
    _ = 16*M*(sqrt (8*(N:ℝ)^2*M)/sqrt X) := by simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    _ = _ := by
      rw [←sqrt_div (by positivity : 0 ≤ 8*(N:ℝ)^2*M)]
      congr 3
      ring

#print axioms reciprocal_cut
#print axioms correlation_cut

end

end OppermannP2.MonotoneGateReciprocalAudit
