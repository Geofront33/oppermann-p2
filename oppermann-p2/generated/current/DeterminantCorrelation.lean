import DeterminantSpacing
import OppermannP2.Analytic.HeadTail.MonotoneGateReciprocalAudit
import Batteries.Tactic.OpenPrivate

/-! Keep the determinant in the inverse reciprocal phase cost until the
frequency pair sum, where the same affine spacing bound applies. -/

namespace OppermannP2.DeterminantCorrelation

open Finset Real
open MonotoneGateReciprocalAudit (cutSum reciprocal_cut)
open ScoreSieveFrequencyGapExperiment (frequency_gap_bounds)
open private phase_abs_norm from OppermannP2.Analytic.HeadTail.MonotoneGateReciprocalAudit


noncomputable section

def positiveCost (M N K : ℕ) (X : ℝ) : ℝ := 32*sqrt (2*K*X/(M*N))

def inverseCost (M N : ℕ) (X : ℝ) : ℝ := 16*M*sqrt (8*M*(N:ℝ)^2/X)

def determinant (d₁ d₂ k₁ k₂ : ℕ) : ℤ := (k₁:ℤ)*d₂-(k₂:ℤ)*d₁

theorem correlation_cut_determinant {M T N K d₁ d₂ k₁ k₂ : ℕ} {X t : ℝ}
    (mp : 0 < M) (ht : T ≤ 2*M) (np : 0 < N) (xp : 0 < X) (tl : X/2 ≤ t) (tu : t ≤ X)
    (d₁l : N ≤ d₁) (d₁u : d₁ < 2*N) (d₂l : N ≤ d₂) (d₂u : d₂ < 2*N)
    (k₁u : k₁ < 2*K) (k₂u : k₂ < 2*K) (neq : k₁*d₂ ≠ k₂*d₁) :
    ‖cutSum M T (t*((k₁:ℝ)/d₁-(k₂:ℝ)/d₂))‖ ≤
      positiveCost M N K X + inverseCost M N X / sqrt ((determinant d₁ d₂ k₁ k₂).natAbs:ℝ) := by
  let C := |t*((k₁:ℝ)/d₁-(k₂:ℝ)/d₂)|
  let Δ : ℝ := (determinant d₁ d₂ k₁ k₂).natAbs
  obtain ⟨lo,hi⟩ := frequency_gap_bounds np xp tl tu d₁l d₁u d₂l d₂u k₁u k₂u neq
  have cp : 0 < C := (by positivity : 0 < X/(8*(N:ℝ)^2)).trans_le lo
  have t0 : 0 < t := (by positivity : 0 < X/2).trans_le tl
  have a0 : (0:ℝ) < d₁ := by exact_mod_cast np.trans_le d₁l
  have b0 : (0:ℝ) < d₂ := by exact_mod_cast np.trans_le d₂l
  have abs_cast : Δ = |(k₁:ℝ)*d₂-(k₂:ℝ)*d₁| := by
    unfold Δ determinant
    rw [← Int.cast_natCast (R := ℝ),Int.natCast_natAbs,Int.cast_abs]
    push_cast
    rfl
  have exact_diff : C = t*(Δ/((d₁:ℝ)*d₂)) := by
    unfold C
    rw [show (k₁:ℝ)/d₁-(k₂:ℝ)/d₂ = ((k₁:ℝ)*d₂-(k₂:ℝ)*d₁)/((d₁:ℝ)*d₂) by field_simp]
    rw [abs_mul,abs_div,abs_of_pos t0,abs_of_pos (mul_pos a0 b0),← abs_cast]
  have Δ0 : 0 < Δ := by
    have ne : determinant d₁ d₂ k₁ k₂ ≠ 0 := by
      intro zero
      have equal : (k₁:ℤ)*d₂ = (k₂:ℤ)*d₁ := sub_eq_zero.mp zero
      exact neq (by exact_mod_cast equal)
    unfold Δ
    exact_mod_cast Int.natAbs_pos.mpr ne
  have d₁R : (d₁:ℝ) ≤ 2*N := by exact_mod_cast d₁u.le
  have d₂R : (d₂:ℝ) ≤ 2*N := by exact_mod_cast d₂u.le
  have den : (d₁:ℝ)*d₂ ≤ 4*(N:ℝ)^2 := by
    nlinarith only [mul_le_mul d₁R d₂R b0.le (by positivity : (0:ℝ) ≤ 2*N)]
  have sharper : X*Δ/(8*(N:ℝ)^2) ≤ C := by
    rw [exact_diff]
    calc
      _ = (X/2)*(Δ/(4*(N:ℝ)^2)) := by ring
      _ ≤ _ := mul_le_mul tl (div_le_div_of_nonneg_left Δ0.le (mul_pos a0 b0) den) (by positivity) t0.le
  rw [phase_abs_norm]
  refine (reciprocal_cut mp ht cp).trans ?_
  change 32*sqrt (C/M)+16*M/sqrt (C/M) ≤ _
  apply add_le_add
  · have h := sqrt_le_sqrt (div_le_div_of_nonneg_right hi (Nat.cast_nonneg M))
    rw [div_div, mul_comm (N:ℝ) M] at h
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  · let A := 8*(M:ℝ)*(N:ℝ)^2/X
    have low := div_le_div_of_nonneg_right sharper (Nat.cast_nonneg M)
    have scale : X*Δ/(8*(N:ℝ)^2)/(M:ℝ) = Δ/A := by unfold A; field_simp
    rw [scale] at low
    have gp : 0 < sqrt (Δ/A) := sqrt_pos.mpr (by unfold A; positivity)
    refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ (16:ℝ)*M) gp (sqrt_le_sqrt low)).trans_eq ?_
    rw [sqrt_div Δ0.le]
    change 16*(M:ℝ)/(sqrt Δ/sqrt A) = 16*(M:ℝ)*sqrt A/sqrt Δ
    rw [div_div_eq_mul_div]

/-- Rectangular short-axis correlation with arbitrary pair-dependent long
cutoffs. The diagonal is deliberately left to the matching-pair estimate. -/
theorem correlation_block_determinants {M N K d₁ d₂ : ℕ} {X t : ℝ}
    (mp : 0 < M) (np : 0 < N) (xp : 0 < X) (tl : X/2 ≤ t) (tu : t ≤ X)
    (d₁l : N ≤ d₁) (d₁u : d₁ < 2*N) (d₂l : N ≤ d₂) (d₂u : d₂ < 2*N)
    (U : Finset ℕ) (upper : ∀ k ∈ U, k < 2*K) (uc : U.card ≤ K)
    (stop : ℕ → ℕ → ℕ) (stopped : ∀ a b, stop a b ≤ 2*M) :
    (∑ k₁ ∈ U, ∑ k₂ ∈ U.filter (fun k₂ => k₁*d₂ ≠ k₂*d₁),
      ‖cutSum M (stop k₁ k₂) (t*((k₁:ℝ)/d₁-(k₂:ℝ)/d₂))‖) ≤
      (K:ℝ)^2 * positiveCost M N K X + inverseCost M N X * (2*K+4*K*sqrt ((K:ℝ)/N)) := by
  let P := positiveCost M N K X
  let I := inverseCost M N X
  let U' (k₁ : ℕ) := U.filter (fun k₂ => k₁*d₂ ≠ k₂*d₁)
  have P0 : 0 ≤ P := by unfold P positiveCost; positivity
  have I0 : 0 ≤ I := by unfold I inverseCost; positivity
  have base : (∑ k₁ ∈ U, ∑ _k₂ ∈ U' k₁, P) ≤ (K:ℝ)^2*P := by
    calc
      _ ≤ ∑ _k₁ ∈ U, (K:ℝ)*P := by
        apply sum_le_sum
        intro k₁ _
        rw [sum_const,nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ P0
        exact_mod_cast ((card_filter_le U _).trans uc : (U' k₁).card ≤ K)
      _ = (U.card:ℝ)*((K:ℝ)*P) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (K:ℝ)*((K:ℝ)*P) := mul_le_mul_of_nonneg_right (by exact_mod_cast uc) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ k₁ ∈ U, ∑ k₂ ∈ U' k₁, (P+I*(1/sqrt ((determinant d₁ d₂ k₁ k₂).natAbs:ℝ))) := by
      apply sum_le_sum
      intro k₁ h₁
      apply sum_le_sum
      intro k₂ h₂
      obtain ⟨h₂,ne⟩ := mem_filter.mp h₂
      simpa only [div_eq_mul_inv, one_mul] using
        correlation_cut_determinant mp (stopped k₁ k₂) np xp tl tu d₁l d₁u d₂l d₂u
          (upper k₁ h₁) (upper k₂ h₂) ne
    _ = (∑ k₁ ∈ U, ∑ _k₂ ∈ U' k₁, P) +
        I*(∑ k₁ ∈ U, ∑ k₂ ∈ U' k₁, 1/sqrt ((determinant d₁ d₂ k₁ k₂).natAbs:ℝ)) := by
      simp_rw [sum_add_distrib, ← mul_sum]
    _ ≤ _ := add_le_add base (mul_le_mul_of_nonneg_left
      (DeterminantSpacing.determinant_block_inverse_root U np d₁l uc) I0)

#print axioms correlation_cut_determinant
#print axioms correlation_block_determinants

end
end OppermannP2.DeterminantCorrelation
