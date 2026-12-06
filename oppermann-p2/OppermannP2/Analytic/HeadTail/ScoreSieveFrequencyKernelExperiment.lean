import OppermannP2.Analytic.HeadTail.ScoreSieveFrequencyGapExperiment

/-! Modular oscillatory estimate. The only arithmetic diagonal input
is a count of pairs with equal reduced rational frequency. -/

namespace OppermannP2.ScoreSieveFrequencyKernelExperiment

open Finset Real LegendreP2.Bilinear
open ScoreSieveFrequencyCauchyExperiment ScoreSieveFrequencyGapExperiment

noncomputable section

def matched (T : Finset (ℕ × ℕ)) : ℕ :=
  ((T ×ˢ T).filter (fun q => q.1.2*q.2.1=q.2.2*q.1.1)).card

def oscillation (I : Finset ℕ) (T : Finset (ℕ × ℕ)) (a : ℕ → ℂ) (b : (ℕ × ℕ) → ℂ) (t : ℝ) : ℂ :=
  ∑ m∈I,a m/(m:ℂ)*∑ q∈T,b q*phase ((t*((q.2:ℝ)/q.1))/m)

def correlationBudget (M N K : ℕ) (X : ℝ) : ℝ :=
  32*sqrt (2*K*X/(M*N)) + 16*M*sqrt (8*M*(N:ℝ)^2/X)

private theorem sqrt_add_upper {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sqrt (a+b) ≤ sqrt a+sqrt b := by
  have non := mul_nonneg (sqrt_nonneg a) (sqrt_nonneg b)
  have powa := sq_sqrt ha
  have powb := sq_sqrt hb
  have pow := sq_sqrt (add_nonneg ha hb)
  nlinarith only [non,powa,powb,pow,sqrt_nonneg (a+b),sqrt_nonneg a,sqrt_nonneg b]

/-- The long-axis reciprocal cost is a parameter. Thus the same
frequency theorem may be used after odd-divisor folds. -/
theorem oscillation_bound {M N K : ℕ} {X t E D rho : ℝ}
    (mp : 0 < M) (np : 0 < N) (xp : 0 < X) (tl : X/2 ≤ t) (tu : t ≤ X)
    (I : Finset ℕ) (T : Finset (ℕ × ℕ)) (a : ℕ → ℂ) (b : (ℕ × ℕ) → ℂ)
    (long : I ⊆ Ico M (2*M)) (reciprocal : (∑ m∈I,‖a m/(m:ℂ)‖^2) ≤ E)
    (short : ∀ q∈T,N ≤ q.1 ∧ q.1 < 2*N ∧ q.2 < 2*K)
    (coeff : ∀ q∈T,‖b q‖ ≤ 1/(N:ℝ))
    (matchCap : (matched T:ℝ) ≤ D) (card : (T.card:ℝ) ≤ rho*N*K) (rho0 : 0 ≤ rho) :
    ‖oscillation I T a b t‖ ≤ sqrt (E*M*D/(N:ℝ)^2)+rho*K*sqrt (E*correlationBudget M N K X) := by
  let C := correlationBudget M N K X
  have c0 : 0 ≤ C := by unfold C correlationBudget; positivity
  have e0 : 0 ≤ E := (sum_nonneg fun _ _=>sq_nonneg _).trans reciprocal
  have d0 : 0 ≤ D := (Nat.cast_nonneg _).trans matchCap
  have k0 : (0:ℝ) ≤ K := Nat.cast_nonneg _
  have n0 : (0:ℝ) < N := by exact_mod_cast np
  have m0 : (0:ℝ) ≤ M := Nat.cast_nonneg _
  let z (q : ℕ × ℕ) := t*((q.2:ℝ)/q.1)
  have diff (q v) : z q-z v = t*((q.2:ℝ)/q.1-(v.2:ℝ)/v.1) := by unfold z; ring
  have norm_diag : ‖innerSum M 0‖ = M := by
    simp [innerSum, phase, Nat.card_Ico, two_mul]
  have pair (q) (hq : q∈T) (v) (hv : v∈T) :
      ‖b q‖*‖b v‖*‖innerSum M (z q-z v)‖ ≤
        (if q.2*v.1=v.2*q.1 then (M:ℝ)/(N:ℝ)^2 else 0) + C/(N:ℝ)^2 := by
    have weights : ‖b q‖*‖b v‖ ≤ 1/(N:ℝ)^2 :=
      (mul_le_mul (coeff q hq) (coeff v hv) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    obtain ⟨ql,qu,qk⟩ := short q hq
    obtain ⟨vl,vu,vk⟩ := short v hv
    rw [diff]
    split_ifs with eq
    · have q0 : (0:ℝ) < q.1 := by exact_mod_cast np.trans_le ql
      have v0 : (0:ℝ) < v.1 := by exact_mod_cast np.trans_le vl
      have er : (q.2:ℝ)*(v.1:ℝ) = (v.2:ℝ)*(q.1:ℝ) := by exact_mod_cast eq
      have fractions : (q.2:ℝ)/q.1 = (v.2:ℝ)/v.1 :=
        (div_eq_div_iff q0.ne' v0.ne').mpr er
      rw [fractions,sub_self,mul_zero,norm_diag]
      calc
        _ ≤ 1/(N:ℝ)^2*M := mul_le_mul_of_nonneg_right weights m0
        _ = (M:ℝ)/(N:ℝ)^2 := by ring
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · have cap : ‖innerSum M (t*((q.2:ℝ)/q.1-(v.2:ℝ)/v.1))‖ ≤ C :=
        correlation_cap mp np xp tl tu ql qu vl vu qk vk eq
      rw [zero_add]
      calc
        _ ≤ 1/(N:ℝ)^2*C := mul_le_mul weights cap (norm_nonneg _) (by positivity)
        _ = _ := by ring
  have count : (∑ q∈T,∑ v∈T,if q.2*v.1=v.2*q.1 then (M:ℝ)/(N:ℝ)^2 else 0) =
      (matched T:ℝ)*((M:ℝ)/(N:ℝ)^2) := by
    unfold matched
    calc
      _ = ∑ w∈T×ˢT,if w.1.2*w.2.1=w.2.2*w.1.1 then (M:ℝ)/(N:ℝ)^2 else 0 :=
        (sum_product T T (fun w => if w.1.2*w.2.1=w.2.2*w.1.1 then (M:ℝ)/(N:ℝ)^2 else 0)).symm
      _ = _ := by rw [←sum_filter]; simp [nsmul_eq_mul]
  have second : (∑ q∈T,∑ v∈T,‖b q‖*‖b v‖*‖innerSum M (z q-z v)‖) ≤
      M*D/(N:ℝ)^2+(rho*K)^2*C := by
    refine (sum_le_sum fun q hq=>sum_le_sum fun v hv=> pair q hq v hv).trans ?_
    simp only [sum_add_distrib]
    rw [count]
    apply add_le_add
    · convert mul_le_mul_of_nonneg_right matchCap (show 0 ≤ (M:ℝ)/(N:ℝ)^2 by positivity) using 1 <;> ring
    · simp only [sum_const,nsmul_eq_mul]
      calc
        _ = (T.card:ℝ)^2*(C/(N:ℝ)^2) := by ring
        _ ≤ (rho*N*K)^2*(C/(N:ℝ)^2) := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg _) card 2) (by positivity)
        _ = _ := by field_simp [n0.ne']
  have normSq : ‖oscillation I T a b t‖^2 ≤ E*(M*D/(N:ℝ)^2+(rho*K)^2*C) := by
    refine (frequency_cauchy I _ T long (fun m=>a m/(m:ℂ)) b z).trans ?_
    exact mul_le_mul reciprocal second (sum_nonneg fun _ _=>sum_nonneg fun _ _=>by positivity) e0
  rw [mul_add,show E*(M*D/(N:ℝ)^2)=E*M*D/N^2 by ring,
      show E*((rho*K)^2*C)=(rho*K)^2*(E*C) by ring] at normSq
  have h := sqrt_le_sqrt normSq
  rw [sqrt_sq (norm_nonneg _)] at h
  refine h.trans ((sqrt_add_upper (by positivity) (by positivity)).trans_eq ?_)
  rw [sqrt_mul (sq_nonneg _),sqrt_sq (mul_nonneg rho0 k0)]

#print axioms oscillation_bound

end
end OppermannP2.ScoreSieveFrequencyKernelExperiment
