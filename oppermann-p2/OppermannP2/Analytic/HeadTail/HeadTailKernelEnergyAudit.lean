import OppermannP2.Analytic.HeadTail.HeadTailBoxKernelAudit

/-! Both Fourier prices are linear in the square root of the long
reciprocal energy, even when their minimum switches branches. -/

namespace OppermannP2.HeadTailKernelEnergy

open Real Finset HeadTailBoxKernel
open ScoreSieveCoprime (dividedAxis quotientBase quotientBase_pos dividedAxis_box)
open ScoreSieveFrequencyBoxExperiment (diagonal positive inverse)
open ScoreSievePrefixFourierKernelExperiment (uniformPrice smallPrice)

noncomputable section

theorem scale_prices (M N : ℕ) (X E rho Q : ℝ) {a : ℝ} (a0 : 0 ≤ a) :
    let scaled := a^2*E
    uniformPrice M N X scaled rho Q = a*uniformPrice M N X E rho Q ∧
      smallPrice M N X scaled rho Q = a*smallPrice M N X E rho Q := by
  intro scaled
  have take_out (x : ℝ) : sqrt (a^2*x) = a*sqrt x := by rw [sqrt_mul (sq_nonneg _),sqrt_sq a0]
  have d : diagonal M N scaled = a*diagonal M N E := by
    unfold diagonal
    rw [show scaled*M*2*(4+log N/2)/N = a^2*(E*M*2*(4+log N/2)/N) by unfold scaled; ring,
      take_out]
  have p : positive M N X scaled rho = a*positive M N X E rho := by
    unfold positive
    rw [show scaled*32*sqrt (2*X/(M*N)) = a^2*(E*32*sqrt (2*X/(M*N))) by unfold scaled; ring,
      take_out]
    ring
  have u : inverse M N X scaled rho = a*inverse M N X E rho := by
    unfold inverse
    rw [show scaled*16*M*sqrt (8*M*(N:ℝ)^2/X) = a^2*(E*16*M*sqrt (8*M*(N:ℝ)^2/X)) by
      unfold scaled; ring, take_out]
    ring
  constructor <;> simp only [uniformPrice,smallPrice,d,p,u] <;> ring

theorem scale_quotient (n A B e M N : ℕ) (E rho : ℝ) {a : ℝ} (a0 : 0 ≤ a) :
    quotientPrice n A B e M N (a^2*E) rho = a*quotientPrice n A B e M N E rho := by
  simp only [quotientPrice]
  obtain ⟨big,small⟩ := scale_prices _ _ _ E rho _ a0
  rw [big,small,←mul_min_of_nonneg _ _ a0]
  ring

theorem quotient_energy (n A B e M N : ℕ) {E : ℝ} (rho : ℝ) (E0 : 0 ≤ E) :
    quotientPrice n A B e M N E rho = sqrt E * quotientPrice n A B e M N 1 rho := by
  calc
    _ = quotientPrice n A B e M N ((sqrt E)^2*1) rho := by rw [sq_sqrt E0,mul_one]
    _ = _ := scale_quotient n A B e M N 1 rho (sqrt_nonneg E)

/-- The coarse energy cap for a quotient works even when the rounded
quotient starts at an odd integer. -/
theorem energy_le_quotient {I : Finset ℕ} {M e : ℕ} (mp : 0 < M) (ep : 0 < e)
    (inside : I ⊆ Ico M (2*M)) :
    (∑ m ∈ dividedAxis I e, 1/(m:ℝ)^2) ≤ 1/(quotientBase M e:ℝ) := by
  let M' := quotientBase M e
  let S := dividedAxis I e
  have fit := dividedAxis_box ep inside
  have basePos : 0 < (M':ℝ) := Nat.cast_pos.mpr (quotientBase_pos mp ep)
  have size : S.card ≤ M' := by
    have le := card_le_card fit
    rw [Nat.card_Ico,two_mul,Nat.add_sub_cancel] at le
    exact le
  calc
    _ ≤ ∑ _ ∈ S, 1/(M':ℝ)^2 := by
      apply sum_le_sum
      intro m hm
      have bound : (M':ℝ) ≤ m := by exact_mod_cast (mem_Ico.mp (fit hm)).1
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ basePos.le bound 2)
    _ = (S.card:ℝ)*(1/(M':ℝ)^2) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (M':ℝ)*(1/(M':ℝ)^2) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) (by positivity)
    _ = _ := by
      change (M':ℝ)*(1/(M':ℝ)^2) = 1/(M':ℝ)
      field_simp [basePos.ne']

#print axioms quotient_energy
#print axioms energy_le_quotient

end
end OppermannP2.HeadTailKernelEnergy
