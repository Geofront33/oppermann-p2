import FrequencyCollisionWindow
import OddReciprocalPhase
import DeterminantCorrelation

namespace OppermannP2.OddCollisionBudget

open Finset Real LegendreP2.Bilinear
open scoped ComplexConjugate
open DeterminantCorrelation (determinant positiveCost inverseCost)
open ScoreSieveFrequencyGapExperiment (frequency_gap_bounds)

noncomputable section

def cut (P T : ℕ) (C : ℝ) : ℂ :=
  ∑ j ∈ Ico P T, phase (C/(2*(j:ℝ)+1))

theorem cut_abs (P T : ℕ) (C : ℝ) : ‖cut P T C‖ = ‖cut P T |C|‖ := by
  by_cases h : 0 ≤ C
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h)]
    have eq : cut P T (-C) = conj (cut P T C) := by
      unfold cut
      rw [map_sum]
      apply sum_congr rfl
      intro j _
      rw [neg_div]
      simpa [phase] using (phase_difference 0 (C/(2*(j:ℝ)+1))).symm
    rw [eq,Complex.norm_conj]

theorem correlation_cut {P T N K d₁ d₂ k₁ k₂ : ℕ} {X t : ℝ}
    (pp : 0 < P) (ht : T ≤ 2*P) (np : 0 < N) (xp : 0 < X) (tl : X/2 ≤ t) (tu : t ≤ X)
    (d₁l : N ≤ d₁) (d₁u : d₁ < 2*N) (d₂l : N ≤ d₂) (d₂u : d₂ < 2*N)
    (k₁u : k₁ < 2*K) (k₂u : k₂ < 2*K) (neq : k₁*d₂ ≠ k₂*d₁) :
    ‖cut P T (t*((k₁:ℝ)/d₁-(k₂:ℝ)/d₂))‖ ≤
      positiveCost (2*P) N K X + inverseCost (2*P) N X / sqrt ((determinant d₁ d₂ k₁ k₂).natAbs:ℝ) := by
  let M := 2*P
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
  rw [cut_abs]
  have raw := OddReciprocalPhase.reciprocal_cut pp ht cp
  have coarse : ‖cut P T C‖ ≤ 32*sqrt (C/(M:ℝ))+16*(M:ℝ)/sqrt (C/(M:ℝ)) := by
    refine raw.trans ?_
    simp only [M,Nat.cast_mul,Nat.cast_ofNat]
    gcongr
    norm_num
  refine coarse.trans (add_le_add ?_ ?_)
  · have h := sqrt_le_sqrt (div_le_div_of_nonneg_right hi (Nat.cast_nonneg M))
    rw [div_div,mul_comm (N:ℝ) (M:ℝ)] at h
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  · let A := 8*(M:ℝ)*(N:ℝ)^2/X
    have low := div_le_div_of_nonneg_right sharper (Nat.cast_nonneg M)
    have scale : X*Δ/(8*(N:ℝ)^2)/(M:ℝ) = Δ/A := by
      have mp : (0:ℝ) < M := by unfold M; positivity
      unfold A
      field_simp
    rw [scale] at low
    have gp : 0 < sqrt (Δ/A) := sqrt_pos.mpr (by unfold A; positivity)
    refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ (16:ℝ)*M) gp (sqrt_le_sqrt low)).trans_eq ?_
    rw [sqrt_div Δ0.le]
    change 16*(M:ℝ)/(sqrt Δ/sqrt A) = 16*(M:ℝ)*sqrt A/sqrt Δ
    rw [div_div_eq_mul_div]

theorem diagonal_sum (J U : Finset ℕ) {P N K : ℕ} {t : ℝ}
    (np : 0 < N) (kp : 0 < K) (short : ∀ d ∈ J, N ≤ d ∧ d < 2*N ∧ Odd d)
    (freq : ∀ k ∈ U, 0 < k ∧ k < 2*K) (cardU : U.card ≤ K)
    (stop : (ℕ×ℕ) → ℕ) :
    let S := J ×ˢ U
    (∑ q ∈ S, ∑ v ∈ S, if q.2*v.1 = v.2*q.1 then
      ‖cut P (min (2*P) (min (stop q/2) (stop v/2))) (t*((q.2:ℝ)/q.1-(v.2:ℝ)/v.1))‖ else 0) ≤
      (P:ℝ)*((K:ℝ)*N*(8+min (log (N:ℝ)) (log (K:ℝ)))/4) := by
  intro S
  have price := FrequencyCollisionWindow.box_matches J U np kp short
    (fun u hu=>(freq u hu).1) (fun u hu=>(freq u hu).2) cardU
  calc
    _ ≤ ∑ q ∈ S, ∑ v ∈ S, if q.2*v.1 = v.2*q.1 then (P:ℝ) else 0 := by
      apply sum_le_sum
      intro q hq
      apply sum_le_sum
      intro v hv
      split_ifs with eq
      · have q0 : (0:ℝ) < q.1 := by exact_mod_cast np.trans_le (short _ (mem_product.mp hq).1).1
        have v0 : (0:ℝ) < v.1 := by exact_mod_cast np.trans_le (short _ (mem_product.mp hv).1).1
        have er : (q.2:ℝ)*v.1=(v.2:ℝ)*q.1 := by exact_mod_cast eq
        rw [(div_eq_div_iff q0.ne' v0.ne').mpr er,sub_self,mul_zero]
        exact OddReciprocalPhase.zero_cut_norm (min_le_left _ _)
      · exact le_rfl
    _ = ∑ w ∈ S ×ˢ S, if w.1.2*w.2.1=w.2.2*w.1.1 then (P:ℝ) else 0 :=
      (sum_product S S (fun w => if w.1.2*w.2.1=w.2.2*w.1.1 then (P:ℝ) else 0)).symm
    _ = (P:ℝ)*((S ×ˢ S).filter (fun w => w.1.2*w.2.1=w.2.2*w.1.1)).card := by
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left price (Nat.cast_nonneg _)

theorem correlation_block {P N K d₁ d₂ : ℕ} {X t : ℝ}
    (pp : 0 < P) (np : 0 < N) (xp : 0 < X) (tl : X/2 ≤ t) (tu : t ≤ X)
    (d₁l : N ≤ d₁) (d₁u : d₁ < 2*N) (d₂l : N ≤ d₂) (d₂u : d₂ < 2*N)
    (U : Finset ℕ) (upper : ∀ k ∈ U, k < 2*K) (uc : U.card ≤ K)
    (T : ℕ → ℕ → ℕ) (stopped : ∀ a b, T a b ≤ 2*P) :
    (∑ k₁ ∈ U, ∑ k₂ ∈ U.filter (fun k₂ => k₁*d₂ ≠ k₂*d₁),
      ‖cut P (T k₁ k₂) (t*((k₁:ℝ)/d₁-(k₂:ℝ)/d₂))‖) ≤
      (K:ℝ)^2 * positiveCost (2*P) N K X +
        inverseCost (2*P) N X * (2*K+4*K*sqrt ((K:ℝ)/N)) := by
  let a := positiveCost (2*P) N K X
  let b := inverseCost (2*P) N X
  let U' (k₁ : ℕ) := U.filter (fun k₂ => k₁*d₂ ≠ k₂*d₁)
  have a0 : 0 ≤ a := by unfold a positiveCost; positivity
  have b0 : 0 ≤ b := by unfold b inverseCost; positivity
  have fixed : (∑ k₁ ∈ U, ∑ _k₂ ∈ U' k₁,a) ≤ (K:ℝ)^2*a := by
    calc
      _ ≤ ∑ _k₁ ∈ U,(K:ℝ)*a := by
        apply sum_le_sum
        intro k₁ _
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast ((card_filter_le U _).trans uc : (U' k₁).card ≤ K)) a0
      _ = (U.card:ℝ)*((K:ℝ)*a) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (K:ℝ)*((K:ℝ)*a) := mul_le_mul_of_nonneg_right (by exact_mod_cast uc) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ k₁ ∈ U, ∑ k₂ ∈ U' k₁,
          (a+b*(1/sqrt ((determinant d₁ d₂ k₁ k₂).natAbs:ℝ))) := by
      apply sum_le_sum
      intro k₁ h₁
      apply sum_le_sum
      intro k₂ h₂
      obtain ⟨h₂,ne⟩ := mem_filter.mp h₂
      simpa [a,b,div_eq_mul_inv] using
        correlation_cut pp (stopped k₁ k₂) np xp tl tu d₁l d₁u d₂l d₂u (upper _ h₁) (upper _ h₂) ne
    _ = (∑ k₁ ∈ U, ∑ _k₂ ∈ U' k₁,a) +
         b*(∑ k₁ ∈ U, ∑ k₂ ∈ U' k₁,1/sqrt ((determinant d₁ d₂ k₁ k₂).natAbs:ℝ)) := by
      simp_rw [sum_add_distrib,←mul_sum]
    _ ≤ _ := add_le_add fixed (mul_le_mul_of_nonneg_left
      (DeterminantSpacing.determinant_block_inverse_root U np d₁l uc) b0)

/-- The actual odd long-axis Cauchy square, retaining the
frequency-limited count only in its equal-frequency part. -/
theorem rectangle_square_of_diagonal {P N K : ℕ} {X t E rho D : ℝ}
    (pp : 0 < P) (np : 0 < N) (xp : 0 < X) (tl : X/2 ≤ t) (tu : t ≤ X)
    (I J U : Finset ℕ) (a : ℕ → ℂ) (b : (ℕ×ℕ) → ℂ) (stop : (ℕ×ℕ) → ℕ)
    (long : I ⊆ Ico (2*P) (4*P)) (odd : ∀ m ∈ I, Odd m)
    (recip : (∑ m ∈ I, ‖a m/(m:ℂ)‖^2) ≤ E)
    (short : ∀ d ∈ J, N ≤ d ∧ d < 2*N ∧ Odd d)
    (freq : ∀ k ∈ U, 0 < k ∧ k < 2*K) (cardU : U.card ≤ K)
    (coeff : ∀ q ∈ J ×ˢ U, ‖b q‖ ≤ 1/(N:ℝ))
    (cardJ : (J.card:ℝ) ≤ rho*N)
    (diagonal : (∑ q ∈ J ×ˢ U,∑ v ∈ J ×ˢ U, if q.2*v.1=v.2*q.1 then ‖b q‖*‖b v‖*
      ‖cut P (min (2*P) (min (stop q/2) (stop v/2))) (t*((q.2:ℝ)/q.1-(v.2:ℝ)/v.1))‖ else 0) ≤ D) :
    ‖∑ m ∈ I, (a m/(m:ℂ)) * ∑ q ∈ J ×ˢ U,
      if m < stop q then b q*phase ((t*((q.2:ℝ)/q.1))/m) else 0‖^2 ≤
      E*(D +
        rho^2*((K:ℝ)^2*positiveCost (2*P) N K X +
          inverseCost (2*P) N X*(2*K+4*K*sqrt ((K:ℝ)/N)))) := by
  let S := J ×ˢ U
  let B := (K:ℝ)^2*positiveCost (2*P) N K X +
    inverseCost (2*P) N X*(2*K+4*K*sqrt ((K:ℝ)/N))
  let equal (q v : ℕ×ℕ) := q.2*v.1 = v.2*q.1
  let endpoint (q v : ℕ×ℕ) := min (2*P) (min (stop q/2) (stop v/2))
  let A (q v : ℕ×ℕ) := ‖cut P (endpoint q v) (t*((q.2:ℝ)/q.1-(v.2:ℝ)/v.1))‖
  have E0 := (sum_nonneg fun m _ => sq_nonneg ‖a m/(m:ℂ)‖).trans recip
  have B0 : 0 ≤ B := by unfold B positiveCost inverseCost; positivity
  have off : (∑ q ∈ S,∑ v ∈ S, if ¬equal q v then A q v else 0) ≤ (J.card:ℝ)^2*B := by
    have reindex :
        (∑ q ∈ S,∑ v ∈ S, if ¬equal q v then A q v else 0) =
        ∑ d₁ ∈ J,∑ d₂ ∈ J,∑ k₁ ∈ U,∑ k₂ ∈ U.filter (fun k₂ => k₁*d₂ ≠ k₂*d₁),
          A (d₁,k₁) (d₂,k₂) := by
      simp_rw [S,sum_product,sum_filter,equal]
      exact sum_congr rfl fun _ _ => sum_comm
    rw [reindex]
    have pair (d₁) (h₁ : d₁ ∈ J) (d₂) (h₂ : d₂ ∈ J) :
        (∑ k₁ ∈ U,∑ k₂ ∈ U.filter (fun k₂ => k₁*d₂ ≠ k₂*d₁),
          A (d₁,k₁) (d₂,k₂)) ≤ B :=
      correlation_block pp np xp tl tu (short d₁ h₁).1 (short d₁ h₁).2.1
        (short d₂ h₂).1 (short d₂ h₂).2.1 U (fun k hk => (freq k hk).2) cardU
        (fun k₁ k₂ => endpoint (d₁,k₁) (d₂,k₂)) (fun _ _ => min_le_left _ _)
    refine (sum_le_sum fun d₁ h₁ => sum_le_sum fun d₂ h₂ => pair d₁ h₁ d₂ h₂).trans_eq ?_
    simp only [sum_const,nsmul_eq_mul]
    ring
  have cauchy := OddReciprocalPhase.physical_phase_gate_cauchy I S long odd
    (fun m => a m/(m:ℂ)) b stop (fun q => t*((q.2:ℝ)/q.1))
  have phase_diff (q v : ℕ×ℕ) :
      t*((q.2:ℝ)/q.1)-t*((v.2:ℝ)/v.1)=t*((q.2:ℝ)/q.1-(v.2:ℝ)/v.1) := by ring
  simp only [phase_diff] at cauchy
  change _ ≤ (∑ m ∈ I, ‖a m/(m:ℂ)‖^2)*(∑ q ∈ S,∑ v ∈ S,‖b q‖*‖b v‖*A q v) at cauchy
  refine cauchy.trans (mul_le_mul recip ?_ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold A; positivity) E0)
  have coeff_cap (q) (hq : q ∈ S) (v) (hv : v ∈ S) : ‖b q‖*‖b v‖*A q v ≤
      (if equal q v then ‖b q‖*‖b v‖*A q v else 0)+
        (1/(N:ℝ)^2)*(if ¬equal q v then A q v else 0) := by
    have weights : ‖b q‖*‖b v‖ ≤ 1/(N:ℝ)^2 :=
      (mul_le_mul (coeff q hq) (coeff v hv) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have bound := mul_le_mul_of_nonneg_right weights (show 0 ≤ A q v by unfold A; positivity)
    by_cases h : equal q v
    · simp [h]
    · simpa [h] using bound
  have c1 := sum_le_sum fun q hq => sum_le_sum fun v hv => coeff_cap q hq v hv
  have density := pow_le_pow_left₀ (Nat.cast_nonneg _) cardJ 2
  have Bcap := mul_le_mul_of_nonneg_right density B0
  refine c1.trans ?_
  calc
    _ = (∑ q ∈ S,∑ v ∈ S,if equal q v then ‖b q‖*‖b v‖*A q v else 0) +
          (1/(N:ℝ)^2)*(∑ q ∈ S,∑ v ∈ S,if ¬equal q v then A q v else 0) := by
      simp only [←mul_sum,sum_add_distrib]
    _ ≤ D+(1/(N:ℝ)^2)*((rho*N)^2*B) := by
      exact add_le_add diagonal (mul_le_mul_of_nonneg_left (off.trans Bcap) (by positivity))
    _ = _ := by
      change D+(1/(N:ℝ)^2)*((rho*N)^2*B) = D + rho^2*B
      field_simp

/-- The unweighted collision estimate is still available for small
short-axis boxes and for older block callers. -/
theorem rectangle_square {P N K : ℕ} {X t E rho : ℝ}
    (pp : 0 < P) (np : 0 < N) (kp : 0 < K) (xp : 0 < X) (tl : X/2 ≤ t) (tu : t ≤ X)
    (I J U : Finset ℕ) (a : ℕ → ℂ) (b : (ℕ×ℕ) → ℂ) (stop : (ℕ×ℕ) → ℕ)
    (long : I ⊆ Ico (2*P) (4*P)) (odd : ∀ m ∈ I, Odd m)
    (recip : (∑ m ∈ I, ‖a m/(m:ℂ)‖^2) ≤ E)
    (short : ∀ d ∈ J, N ≤ d ∧ d < 2*N ∧ Odd d)
    (freq : ∀ k ∈ U, 0 < k ∧ k < 2*K) (cardU : U.card ≤ K)
    (coeff : ∀ q ∈ J ×ˢ U, ‖b q‖ ≤ 1/(N:ℝ))
    (cardJ : (J.card:ℝ) ≤ rho*N) :
    ‖∑ m ∈ I, (a m/(m:ℂ)) * ∑ q ∈ J ×ˢ U,
      if m < stop q then b q*phase ((t*((q.2:ℝ)/q.1))/m) else 0‖^2 ≤
      E*((P:ℝ)*((K:ℝ)*N*(8+min (log (N:ℝ)) (log (K:ℝ)))/4)/(N:ℝ)^2 +
        rho^2*((K:ℝ)^2*positiveCost (2*P) N K X +
          inverseCost (2*P) N X*(2*K+4*K*sqrt ((K:ℝ)/N)))) := by
  apply rectangle_square_of_diagonal pp np xp tl tu I J U a b stop long odd recip short freq cardU coeff cardJ
  let S := J ×ˢ U
  let eq (q v : ℕ×ℕ) := q.2*v.1=v.2*q.1
  let A (q v : ℕ×ℕ) := ‖cut P (min (2*P) (min (stop q/2) (stop v/2)))
    (t*((q.2:ℝ)/q.1-(v.2:ℝ)/v.1))‖
  change (∑ q ∈ S,∑ v ∈ S,if eq q v then ‖b q‖*‖b v‖*A q v else 0) ≤ _
  have diag := diagonal_sum J U (P:=P) (t:=t) np kp short freq cardU stop
  change (∑ q ∈ S,∑ v ∈ S,if eq q v then A q v else 0) ≤ _ at diag
  calc
    _ ≤ ∑ q ∈ S,∑ v ∈ S,(1/(N:ℝ)^2)*(if eq q v then A q v else 0) := by
      apply sum_le_sum
      intro q hq
      apply sum_le_sum
      intro v hv
      have c : ‖b q‖*‖b v‖ ≤ 1/(N:ℝ)^2 :=
        (mul_le_mul (coeff q hq) (coeff v hv) (norm_nonneg _) (by positivity)).trans_eq (by ring)
      split_ifs
      · exact mul_le_mul_of_nonneg_right c (norm_nonneg _)
      · simp
    _ ≤ _ := by
      simp only [←mul_sum]
      exact (mul_le_mul_of_nonneg_left diag (by positivity : 0 ≤ 1/(N:ℝ)^2)).trans_eq (by ring)

#print axioms correlation_cut
#print axioms diagonal_sum
#print axioms rectangle_square_of_diagonal
#print axioms rectangle_square

end
end OppermannP2.OddCollisionBudget
