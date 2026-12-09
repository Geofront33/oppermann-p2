import ImprovedFrequencyTent
import Mathlib.Analysis.SpecificLimits.Normed

namespace OppermannP2.FrequencyLogGeometric

open Finset Real

/-- A logarithm varying from one Fourier band to the next is charged
by one first moment of the geometric tail. -/
theorem sqrt_moment {q A c : ℝ} (q0 : 0 ≤ q) (q1 : q < 1)
    (A0 : 0 ≤ A) (c0 : 0 ≤ c) (n : ℕ) :
    (∑ i ∈ range n, q^i*sqrt (A+(i:ℝ)*c)) ≤
      sqrt (A+c*q/(1-q))/(1-q) := by
  have one : 0 < 1-q := sub_pos.mpr q1
  have qnorm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_nonneg q0]
  have gs := hasSum_geometric_of_norm_lt_one qnorm
  have gs1 := hasSum_coe_mul_geometric_of_norm_lt_one qnorm
  have zeroMoment : (∑ i ∈ range n,q^i) ≤ 1/(1-q) := by
    have cap := gs.summable.sum_le_tsum (range n) (fun i _ => pow_nonneg q0 i)
    simpa [gs.tsum_eq,one_div] using cap
  have firstMoment : (∑ i ∈ range n, (i:ℝ)*q^i) ≤ q/(1-q)^2 := by
    have cap := gs1.summable.sum_le_tsum (range n) (fun i _ => by positivity)
    simpa [gs1.tsum_eq] using cap
  have moment : (∑ i ∈ range n,q^i*(A+(i:ℝ)*c)) ≤ (A+c*q/(1-q))/(1-q) := by
    have identity : (∑ i ∈ range n,q^i*(A+(i:ℝ)*c)) =
        A*(∑ i∈range n,q^i)+c*(∑ i∈range n,(i:ℝ)*q^i) := by
      simp only [mul_sum,←sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [identity]
    exact (add_le_add (mul_le_mul_of_nonneg_left zeroMoment A0)
      (mul_le_mul_of_nonneg_left firstMoment c0)).trans_eq (by field_simp)
  have g0 (i : ℕ) : 0 ≤ A+(i:ℝ)*c := by positivity
  have weigh (i : ℕ) : sqrt (q^i)*sqrt (q^i*(A+(i:ℝ)*c)) =
      q^i*sqrt (A+(i:ℝ)*c) := by
    rw [sqrt_mul (pow_nonneg q0 i),←mul_assoc,mul_self_sqrt (pow_nonneg q0 i)]
  have raw := Real.sum_sqrt_mul_sqrt_le (ι := ℕ) (range n)
    (f := fun i : ℕ => q^i) (g := fun i : ℕ => q^i*(A+(i:ℝ)*c))
    (fun i => pow_nonneg q0 i) (fun i => mul_nonneg (pow_nonneg q0 i) (g0 i))
  simp only [weigh] at raw
  refine raw.trans ((mul_le_mul (sqrt_le_sqrt zeroMoment) (sqrt_le_sqrt moment)
    (sqrt_nonneg _) (sqrt_nonneg _)).trans_eq ?_)
  rw [sqrt_div (by positivity : 0 ≤ A+c*q/(1-q)),sqrt_div zero_le_one,sqrt_one]
  have sr : 0 < sqrt (1-q) := sqrt_pos.mpr one
  rw [show 1-q = sqrt (1-q)^2 by rw [sq_sqrt one.le]]
  rw [sqrt_sq sr.le]
  field_simp

noncomputable def tailRatio : ℝ := (2:ℝ)^(-(3/2:ℝ))

private theorem tail_ratio_square : tailRatio^2 = 1/8 := by
  unfold tailRatio
  calc
    _ = (2:ℝ)^(-(3/2:ℝ)*(2:ℕ)) := by rw [rpow_mul (by norm_num : (0:ℝ) ≤ 2),rpow_natCast]
    _ = (2:ℝ)^(-(3:ℝ)) := by norm_num
    _ = 1/8 := by
      rw [rpow_neg (by norm_num : (0:ℝ) ≤ 2),show (3:ℝ)=(3:ℕ) by norm_num,rpow_natCast]
      norm_num

theorem tail_ratio_pos : 0 < tailRatio := by unfold tailRatio; positivity

theorem tail_ratio_small : tailRatio < 1 := by
  nlinarith only [tail_ratio_square,tail_ratio_pos, sq_nonneg (tailRatio-1)]

theorem tail_ratio_slack : log 2*tailRatio/(1-tailRatio) ≤ 0.4 := by
  have root : tailRatio ≤ 0.354 := by
    nlinarith only [tail_ratio_square,tail_ratio_pos,
      sq_nonneg (tailRatio-(0.354:ℝ))]
  have lo0 : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
  have hi : log (2:ℝ) ≤ 0.694 := by linarith only [Real.log_two_lt_d9]
  have prod := mul_le_mul hi root tail_ratio_pos.le (by norm_num : (0:ℝ) ≤ 0.694)
  exact (div_le_iff₀ (sub_pos.mpr tail_ratio_small)).mpr (by linarith only [root,prod])

theorem scaled_dyadic_sqrt_moment {N H A c : ℝ}
    (np : 1 ≤ N) (hp : 1 ≤ H) (A0 : 0 ≤ A) (c0 : 0 ≤ c) (n : ℕ) :
    (∑ i ∈ range n, tailRatio^i*sqrt (A+c*min (log N) (log (H*2^i)))) ≤
      sqrt (A+c*min (log N) (log H)+c*0.4)/(1-tailRatio) := by
  have lg : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
  have al : 0 ≤ A+c*min (log N) (log H) :=
    add_nonneg A0 (mul_nonneg c0 (le_min (log_nonneg np) (log_nonneg hp)))
  have band (i : ℕ) : min (log N) (log (H*2^i)) ≤ min (log N) (log H)+(i:ℝ)*log 2 := by
    rw [log_mul (by positivity) (by positivity),log_pow]
    have i0 : 0 ≤ (i:ℝ)*log 2 := by positivity
    by_cases order : log N ≤ log H
    · rw [min_eq_left order,min_eq_left (order.trans (by linarith only [i0]))]
      linarith only [i0]
    · rw [min_eq_right (le_of_not_ge order)]
      exact min_le_right _ _
  have expanded (i : ℕ) : A+c*min (log N) (log (H*2^i)) ≤
      A+c*min (log N) (log H)+(i:ℝ)*(c*log 2) := by
    exact (add_le_add_right (mul_le_mul_of_nonneg_left (band i) c0) A).trans_eq (by ring)
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sqrt_le_sqrt (expanded i))
    (pow_nonneg tail_ratio_pos.le i)).trans ?_
  refine (sqrt_moment tail_ratio_pos.le tail_ratio_small al (mul_nonneg c0 lg) n).trans ?_
  have loss : c*log 2*tailRatio/(1-tailRatio) ≤ c*0.4 := by
    simpa [mul_assoc,mul_div_assoc] using mul_le_mul_of_nonneg_left tail_ratio_slack c0
  exact div_le_div_of_nonneg_right (sqrt_le_sqrt (add_le_add_right loss _))
    (sub_nonneg.mpr tail_ratio_small.le)

theorem clipped_scaled_dyadic_sqrt_moment {N H A c : ℝ}
    (np : 1 ≤ N) (hp : 1 ≤ H) (A0 : 0 ≤ A) (c0 : 0 ≤ c) (n : ℕ) :
    (∑ i ∈ range n, tailRatio^i*sqrt (A+c*min (log N) (log (H*2^i)))) ≤
      sqrt (A+c*min (log N) (log H+0.4))/(1-tailRatio) := by
  by_cases cap : log N ≤ log H+0.4
  · rw [min_eq_left cap]
    have root (i : ℕ) : sqrt (A+c*min (log N) (log (H*2^i))) ≤ sqrt (A+c*log N) :=
      sqrt_le_sqrt (add_le_add_right (mul_le_mul_of_nonneg_left (min_le_left _ _) c0) A)
    calc
      _ ≤ ∑ i ∈ range n,sqrt (A+c*log N)*tailRatio^i := by
        apply sum_le_sum
        intro i _
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (root i) (pow_nonneg tail_ratio_pos.le i)
      _ ≤ _ := ScoreSieveDyadicFrequencyExperiment.geometric_budget
        tail_ratio_pos.le tail_ratio_small (sqrt_nonneg _) n
  · have h1 : log H ≤ log N := by linarith only [lt_of_not_ge cap]
    rw [min_eq_right (le_of_lt (lt_of_not_ge cap))]
    have raw := scaled_dyadic_sqrt_moment np hp A0 c0 n
    rw [min_eq_right h1] at raw
    rw [show A+c*(log H+0.4)=A+c*log H+c*0.4 by ring]
    exact raw

/-- Each dyadic band has a different logarithmic diagonal coefficient.
The entire high-frequency tail uses only a fixed addition of 0.4 to
the initial logarithm. -/
theorem dyadic_sqrt_moment {N H : ℝ} (np : 1 ≤ N) (hp : 1 ≤ H) (n : ℕ) :
    (∑ i ∈ range n, tailRatio^i*sqrt (8+min (log N) (log (H*2^i)))) ≤
      sqrt (8+min (log N) (log H)+0.4)/(1-tailRatio) := by
  have lg : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
  have al : 0 ≤ 8+min (log N) (log H) :=
    add_nonneg (by norm_num) (le_min (log_nonneg np) (log_nonneg hp))
  have log_band (i : ℕ) : log (H*2^i) = log H+(i:ℝ)*log 2 := by
    rw [log_mul (by positivity) (by positivity),log_pow]
  have band (i : ℕ) : 8+min (log N) (log (H*2^i)) ≤
      (8+min (log N) (log H))+(i:ℝ)*log 2 := by
    rw [log_band]
    have i0 : 0 ≤ (i:ℝ)*log 2 := by positivity
    by_cases order : log N ≤ log H
    · rw [min_eq_left order,min_eq_left (order.trans (by linarith only [i0]))]
      linarith only [i0]
    · rw [min_eq_right (le_of_not_ge order)]
      linarith only [min_le_right (log N) (log H+(i:ℝ)*log 2)]
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sqrt_le_sqrt (band i))
    (pow_nonneg tail_ratio_pos.le i)).trans ?_
  refine (sqrt_moment tail_ratio_pos.le tail_ratio_small al lg n).trans ?_
  exact div_le_div_of_nonneg_right (sqrt_le_sqrt (add_le_add_right tail_ratio_slack _))
    (sub_nonneg.mpr tail_ratio_small.le)

/-- Collect the actual positive and negative Fourier bands with a
scale-dependent diagonal and any separately controlled off-diagonal tail. -/
theorem signed_tail {f : ℤ → ℂ} {v : ℂ}
    (series : HasSum f v) (zero : f 0 = 0) {H N : ℕ} (hp : 0 < H) (np : 0 < N)
    {D lowCost offCost : ℝ} (D0 : 0 ≤ D) (off : ℕ → ℝ)
    (lo : ‖∑ k ∈ Ico 1 H,f k‖ + ‖∑ k ∈ Ico 1 H,f (-k:ℤ)‖ ≤ lowCost)
    (high : ∀ i : ℕ,
      ‖∑ k ∈ Ico (H*2^i) (H*2^(i+1)),f k‖ +
        ‖∑ k ∈ Ico (H*2^i) (H*2^(i+1)),f (-k:ℤ)‖ ≤
      D*(tailRatio^i*sqrt (8+min (log (N:ℝ)) (log ((H:ℝ)*2^i)))) + off i)
    (off_sum : ∀ n, (∑ i ∈ range n,off i) ≤ offCost) :
    ‖v‖ ≤ lowCost+
      (D*(sqrt (8+min (log (N:ℝ)) (log (H:ℝ))+0.4)/(1-tailRatio))+offCost) := by
  refine ScoreSieveDyadicFrequencyExperiment.signed_blocks_le series zero hp
    (fun i => D*(tailRatio^i*sqrt (8+min (log (N:ℝ)) (log ((H:ℝ)*2^i))))+off i)
    lo high (fun j => ?_)
  rw [sum_add_distrib,←mul_sum]
  exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left
    (dyadic_sqrt_moment (by exact_mod_cast np) (by exact_mod_cast hp) j) D0) (off_sum j))

theorem scaled_signed_tail {f : ℤ → ℂ} {v : ℂ}
    (series : HasSum f v) (zero : f 0 = 0) {H N : ℕ} (hp : 0 < H) (np : 0 < N)
    {A c D lowCost offCost : ℝ} (A0 : 0 ≤ A) (c0 : 0 ≤ c) (D0 : 0 ≤ D) (off : ℕ → ℝ)
    (lo : ‖∑ k ∈ Ico 1 H,f k‖ + ‖∑ k ∈ Ico 1 H,f (-k:ℤ)‖ ≤ lowCost)
    (high : ∀ i : ℕ,
      ‖∑ k ∈ Ico (H*2^i) (H*2^(i+1)),f k‖ +
        ‖∑ k ∈ Ico (H*2^i) (H*2^(i+1)),f (-k:ℤ)‖ ≤
      D*(tailRatio^i*sqrt (A+c*min (log (N:ℝ)) (log ((H:ℝ)*2^i)))) + off i)
    (off_sum : ∀ n, (∑ i ∈ range n,off i) ≤ offCost) :
    ‖v‖ ≤ lowCost+
      (D*(sqrt (A+c*min (log (N:ℝ)) (log (H:ℝ)+0.4))/(1-tailRatio))+offCost) := by
  refine ScoreSieveDyadicFrequencyExperiment.signed_blocks_le series zero hp
    (fun i => D*(tailRatio^i*sqrt (A+c*min (log (N:ℝ)) (log ((H:ℝ)*2^i))))+off i)
    lo high (fun j => ?_)
  rw [sum_add_distrib,←mul_sum]
  exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left
    (clipped_scaled_dyadic_sqrt_moment (by exact_mod_cast np) (by exact_mod_cast hp) A0 c0 j) D0) (off_sum j))

#print axioms sqrt_moment
#print axioms dyadic_sqrt_moment
#print axioms signed_tail
#print axioms scaled_signed_tail

end OppermannP2.FrequencyLogGeometric
