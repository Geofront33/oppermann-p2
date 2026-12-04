module

public import LegendreP2.FullScoreFejer

@[expose] public section

namespace LegendreP2.FullScore
open Bilinear Salt.LS Salt.Weil
open scoped BigOperators ComplexConjugate
noncomputable section

theorem remainder_bound {ι : Type*} (I : Finset ι) (c : ι → ℂ) (x : ι → ℝ)
    {N J : ℕ} (hN : 0 < N) (hlo : 2^J ≤ N) (hhi : N ≤ 2*2^J)
    {S : ℝ} (hS : 0 ≤ S)
    (modes : ∀ k : ℤ, k ≠ 0 → k.natAbs ≤ N → ‖mode I (fun i => (‖c i‖:ℂ)) x k‖ ≤ S) :
    (N:ℝ)*‖∑ i ∈ I, c i*sawtoothRem N (x i)‖ ≤
      5.3*(((J:ℝ)+1)*(∑ i ∈ I, ‖c i‖) +2*(N:ℝ)*S) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hweigh i : (N:ℝ)*‖c i*sawtoothRem N (x i)‖ ≤
      5.3*∑ j ∈ Finset.range (J+1), ‖c i‖*kernel (2^j) (x i) := by
    have h2:=kernel_sum (J:=J) (by exact_mod_cast hhi : (N:ℝ)≤2*(2:ℝ)^J) (x i)
    rw [norm_mul,←Finset.mul_sum]
    linarith only [mul_le_mul_of_nonneg_left h2 (norm_nonneg (c i))]
  have hker j (hj : j ∈ Finset.range (J+1)) :=
    kernel_mean_bound I c x (2^j) (by positivity) hS (fun k hkn habs =>
      modes k hkn ((habs.le.trans (Nat.pow_le_pow_right (by decide) (by simpa using hj))).trans hlo))
  have hgeom : (∑ j ∈ Finset.range (J+1), ((2:ℕ)^j:ℝ)) ≤ 2*N := by
    have hpow : ∀ k : ℕ, (∑ j ∈ Finset.range (k+1), (2:ℝ)^j)+1=2*(2:ℝ)^k := by
      intro k
      induction k with
      | zero => norm_num
      | succ j ih => rw [Finset.sum_range_succ, pow_succ]; linarith
    have hl' : (2:ℝ)^J ≤ N := by exact_mod_cast hlo
    push_cast
    linarith only [hpow J,hl']
  calc
    _ ≤ (N:ℝ)*∑ i ∈ I, ‖c i*sawtoothRem N (x i)‖ := by
      exact mul_le_mul_of_nonneg_left (norm_sum_le ..) hN'.le
    _ ≤ ∑ i ∈ I, 5.3*∑ j ∈ Finset.range (J+1), ‖c i‖*kernel (2^j) (x i) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hweigh i
    _ = 5.3*∑ j ∈ Finset.range (J+1), ∑ i ∈ I, ‖c i‖*kernel (2^j) (x i) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 5.3*∑ j ∈ Finset.range (J+1), ((∑ i ∈ I, ‖c i‖) + (↑(2^j:ℕ):ℝ)*S) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hker) (by norm_num)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul, ← Finset.sum_mul]
      push_cast
      have hgeom' : (∑ j ∈ Finset.range (J+1), (2:ℝ)^j) ≤ 2*N := by simpa using hgeom
      linarith only [mul_le_mul_of_nonneg_right hgeom' hS]

private def frequencies (N : ℕ) := (Finset.Icc (-(N:ℤ)) (N:ℤ)).erase 0

private theorem sum_inverse_freq (N : ℕ) :
    (∑ k ∈ frequencies N, (|((k:ℤ):ℝ)|)⁻¹) = 2*(harmonic N:ℝ) := by
  induction N with
  | zero => simp [frequencies,harmonic]
  | succ n ih =>
    have heq : frequencies (n+1) = insert ((n:ℤ)+1) (insert (-((n:ℤ)+1)) (frequencies n)) := by
      simpa only [frequencies, Nat.cast_add, Nat.cast_one] using icc_erase_succ n
    have hpos : ((n:ℤ)+1) ∉ insert (-((n:ℤ)+1)) (frequencies n) := by
      simp only [frequencies,Finset.mem_insert,Finset.mem_erase,Finset.mem_Icc]; omega
    have hneg : -((n:ℤ)+1) ∉ frequencies n := by
      simp only [frequencies,Finset.mem_erase,Finset.mem_Icc]; omega
    rw [heq,Finset.sum_insert hpos,Finset.sum_insert hneg,ih]
    simp only [Int.cast_add, Int.cast_neg, Int.cast_one, Int.cast_natCast, abs_neg,
      abs_of_nonneg (show 0 ≤ (n:ℝ)+1 by positivity)]
    simp [harmonic,Finset.sum_range_succ]; ring

private theorem phase_eq_salt (t : ℝ) : phase t = Salt.LS.e t := by
  unfold phase Salt.LS.e
  congr 1; push_cast; ring

/-- Weighted norm of the principal Fourier polynomial. -/
theorem polynomial_bound {ι : Type*} (I : Finset ι) (c : ι → ℂ) (x : ι → ℝ)
    (N : ℕ) {S : ℝ} (hS : 0 ≤ S)
    (modes : ∀ k : ℤ, k ≠ 0 → k.natAbs ≤ N → ‖mode I c x k‖ ≤ S) :
    ‖∑ i ∈ I, c i*sawtoothFourier N (x i)‖ ≤ S/3*(1+Real.log N) := by
  classical
  let den (k : ℤ) := 2*(Real.pi:ℂ)*Complex.I*(k:ℂ)
  have hsum : ∑ i ∈ I, c i*sawtoothFourier N (x i) =
      -∑ k ∈ frequencies N, mode I c x k / den k := by
    simp only [sawtoothFourier,frequencies,mul_neg,Finset.sum_neg_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    unfold mode den
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [phase_eq_salt, mul_div_assoc]
  rw [hsum,norm_neg]
  calc
    _ ≤ ∑ k ∈ frequencies N, ‖mode I c x k / den k‖ := norm_sum_le ..
    _ ≤ ∑ k ∈ frequencies N, (S/6)*(|(k:ℝ)|)⁻¹ := by
      apply Finset.sum_le_sum
      intro k hk
      have ⟨hk',hmem⟩ := Finset.mem_erase.mp hk
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hmem
      have hnm := modes k hk' (by omega)
      have hkn : 0 < |(k:ℝ)| := abs_pos.mpr (by exact_mod_cast hk')
      have hp : (6:ℝ) ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
      have hd : ‖den k‖ = (2*Real.pi)*|(k:ℝ)| := by
        simp [den, Complex.norm_intCast, Real.pi_pos.le]
      rw [norm_div,hd,← div_eq_mul_inv]
      rw [div_div]
      exact div_le_div₀ hS hnm (by positivity) (mul_le_mul_of_nonneg_right hp hkn.le)
    _ = (S/6)*(2*(harmonic N:ℝ)) := by rw [← Finset.mul_sum, sum_inverse_freq]
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) hS]

/-- Weighted, finite, quantitative sawtooth discrepancy. -/
theorem discrepancy {ι : Type*} (I : Finset ι) (c : ι → ℂ) (x : ι → ℝ)
    {N J : ℕ} (hN : 0 < N) (hlo : 2^J ≤ N) (hhi : N ≤ 2*2^J)
    {S : ℝ} (hS : 0 ≤ S)
    (modes : ∀ k : ℤ, k ≠ 0 → k.natAbs ≤ N → ‖mode I c x k‖ ≤ S)
    (absModes : ∀ k : ℤ, k ≠ 0 → k.natAbs ≤ N → ‖mode I (fun i => (‖c i‖:ℂ)) x k‖ ≤ S) :
    ‖∑ i ∈ I, c i*(sawtooth (x i):ℂ)‖ ≤
      S/3*(1+Real.log N) +
        5.3*(((J:ℝ)+1)*(∑ i ∈ I, ‖c i‖)/(N:ℝ) + 2*S) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have he := remainder_bound I c x hN hlo hhi hS absModes
  have hrem : ‖∑ i ∈ I, c i*sawtoothRem N (x i)‖ ≤
      5.3*(((J:ℝ)+1)*(∑ i ∈ I, ‖c i‖)/(N:ℝ) + 2*S) := by
    apply le_of_mul_le_mul_left (a := (N:ℝ)) _ hN'
    apply he.trans_eq; field_simp
  have heq i : c i*(sawtooth (x i):ℂ) = c i*sawtoothFourier N (x i) + c i*sawtoothRem N (x i) := by
    rw [sawtooth_fourier_expansion N, mul_add]
  simp_rw [heq]
  rw [Finset.sum_add_distrib]
  exact (norm_add_le ..).trans (add_le_add (polynomial_bound I c x N hS modes) hrem)


end
end LegendreP2.FullScore
