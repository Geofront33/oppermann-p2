module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.Harmonic.Bounds
public import LegendreP2.Bilinear
public import LegendreP2.Salt.Sawtooth

@[expose] public section

namespace LegendreP2.Bilinear

open scoped BigOperators ComplexConjugate
open Salt.LS Salt.Weil

noncomputable section

/-- Finite Fejér kernel, with its value at the integers included. -/
def kernel (m : ℕ) (x : ℝ) : ℝ :=
  ‖∑ j ∈ Finset.range m, phase (j*x)‖^2/m

theorem kernel_nonneg (m : ℕ) (x : ℝ) : 0 ≤ kernel m x := by
  unfold kernel; positivity

@[simp] private theorem kernel_one (x : ℝ) : kernel 1 x = 1 := by simp [kernel, phase]

private theorem phase_sub_round (j : ℕ) (x : ℝ) :
    phase ((j:ℝ)*x) = phase ((j:ℝ)*(x-round x)) := by
  have h := Salt.ExpSum.eK_add_intCast ((j:ℝ)*(x-round x)) ((j:ℤ)*round x)
  change phase _ = phase _ at h
  convert h using 2
  push_cast
  ring

/-- All phases in the kernel have real part at least one half on this short
arc. Rounding works on both sides of every integer. -/
theorem kernel_near {m : ℕ} (hm : 0 < m) (x : ℝ)
    (h : 16*(m:ℝ)*dist₁ x 0 ≤ 1) : (m:ℝ)/4 ≤ kernel m x := by
  have hdist : dist₁ x 0 = |x-round x| := by simp [dist₁]
  have hdelta := dist₁_nonneg x 0
  have hterm j (hj : j ∈ Finset.range m) : (1/2:ℝ) ≤ (phase (j*x)).re := by
    have hnorm : ‖phase ((j:ℝ)*x)-1‖ ≤ 2*Real.pi*(j:ℝ)*dist₁ x 0 := by
      rw [phase_sub_round, hdist]
      unfold phase
      rw [mul_comm _ Complex.I]
      apply le_trans (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*((j:ℝ)*(x-round x))))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi),
        abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
      apply le_of_eq; ring
    have hj' : (j:ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.mp hj).le
    have hupper : 2*Real.pi*(j:ℝ)*dist₁ x 0 ≤ 8*(m:ℝ)*dist₁ x 0 :=
      mul_le_mul_of_nonneg_right (mul_le_mul (by linarith [Real.pi_lt_four]) hj'
        (Nat.cast_nonneg _) (by norm_num)) hdelta
    have hreal := Complex.re_le_norm (1-phase ((j:ℝ)*x))
    rw [Complex.sub_re, Complex.one_re, norm_sub_rev] at hreal
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [← Complex.re_sum] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hlow := hsum.trans (Complex.re_le_norm _)
  unfold kernel
  rw [le_div_iff₀ (show 0 < (m:ℝ) by exact_mod_cast hm)]
  nlinarith only [pow_le_pow_left₀ (show 0 ≤ (m:ℝ)*(1/2) by positivity) hlow 2]

/-- A positive trigonometric polynomial of degree at most 2^J−1 majorizes
the truncated sawtooth error. This deliberately uses a dyadic sum of kernels. -/
theorem dyadic_sawtooth_majorant {N : ℕ} (hN : 0 < N) (J : ℕ) (hNJ : (N:ℝ) ≤ 2*(2:ℝ)^J) (x : ℝ) :
    (N:ℝ) * sawtoothMajorant N x ≤
      128 * ∑ i ∈ Finset.range (J+1), kernel (2^i) x := by
  classical
  let δ := dist₁ x 0
  let K := (N:ℝ)
  let A := sawtoothMajorant N x
  have hK : 0 < K := by dsimp [K]; positivity
  have hδ : 0 ≤ δ := dist₁_nonneg x 0
  have hA : A ≤ 1 := by dsimp [A, sawtoothMajorant]; split_ifs <;> simp
  have bound (hpos : 0 < δ) : K * A ≤ 1/δ := by
    dsimp [A, sawtoothMajorant]
    rw [if_neg hpos.ne']
    have hh := mul_le_mul_of_nonneg_left (min_le_left ((K*δ)⁻¹) 1) hK.le
    apply hh.trans
    field_simp
    norm_num
  have help (i : ℕ) (hi : i ≤ J) : kernel (2^i) x ≤ ∑ k ∈ Finset.range (J+1), kernel (2^k) x :=
    Finset.single_le_sum (fun k _ => kernel_nonneg (2^k) x) (a := i) (Finset.mem_range.mpr (by omega))
  change K*A ≤ _
  by_cases far : 1 < 16*δ
  · have hd : 0 < δ := by linarith
    have h16 : 1/δ ≤ 16 := (div_le_iff₀ hd).mpr (by linarith)
    have hone := help 0 (Nat.zero_le _)
    simp only [pow_zero,kernel_one] at hone
    linarith only [bound hd,h16,hone]
  · let P (j : ℕ) := 16*(2:ℝ)^j*δ ≤ 1
    let j := Nat.findGreatest P J
    have hj : j ≤ J := Nat.findGreatest_le _
    have hp : P j := Nat.findGreatest_spec (Nat.zero_le J) (show P 0 by dsimp [P]; linarith)
    have hk := kernel_near (m := 2^j) (by positivity) x (by simpa [P,δ] using hp)
    push_cast at hk
    have hdom := hk.trans (help j hj)
    by_cases top : j = J
    · rw [top] at hdom
      have hka := mul_le_mul_of_nonneg_left hA hK.le
      dsimp [K] at *; linarith only [hka,hdom,hK,hNJ]
    · have hfail : ¬ P (j+1) := fun h => Nat.not_succ_le_self j
        (Nat.le_findGreatest (by omega : j+1 ≤ J) h)
      have hbig : 1 < 32*(2:ℝ)^j*δ := by
        dsimp [P] at hfail; rw [pow_succ] at hfail; linarith
      have hd : 0 < δ := by
        by_contra! h'; have : δ = 0 := le_antisymm h' hδ
        rw [this,mul_zero] at hbig
        linarith
      have h32 := (div_le_iff₀ hd).mpr hbig.le
      linarith only [bound hd, h32,hdom]

def mode {ι : Type*} (I : Finset ι) (c : ι → ℂ) (x : ι → ℝ) (k : ℤ) : ℂ :=
  ∑ i ∈ I, c i * phase (k*x i)

/-- A bound on the nonconstant frequencies of the positive measure with
weights |c_i| controls its Fejér averages. The diagonal contributes its mass. -/
theorem kernel_mean_bound {ι : Type*} (I : Finset ι) (c : ι → ℂ) (x : ι → ℝ)
    (m : ℕ) (hm : 0 < m) {S : ℝ} (hS : 0 ≤ S)
    (modes : ∀ k : ℤ, k ≠ 0 → k.natAbs < m → ‖mode I (fun i => (‖c i‖:ℂ)) x k‖ ≤ S) :
    (∑ i ∈ I, ‖c i‖ * kernel m (x i)) ≤ (∑ i ∈ I, ‖c i‖) + m*S := by
  let K (j k : ℕ) := (mode I (fun i => (‖c i‖:ℂ)) x ((j:ℤ)-k)).re
  have hred : (m:ℝ)*(∑ i ∈ I, ‖c i‖*kernel m (x i)) =
      ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, K j k := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ i ∈ I, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m,
          ‖c i‖ * (phase (((j:ℤ)-k : ℤ) * x i)).re := by
        apply Finset.sum_congr rfl
        intro i _
        unfold kernel
        have hcancel (v w : ℝ) : (m:ℝ)*(v*(w/m)) = v*w := by field_simp
        rw [hcancel]
        rw [complex_sq_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [phase_difference]
        push_cast
        rw [sub_mul]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        simp [K,mode,Complex.re_sum,Complex.mul_re]
  have hrow j (hj : j ∈ Finset.range m) : (∑ k ∈ Finset.range m, K j k) ≤
      (∑ i ∈ I, ‖c i‖) + m*S := by
    have hterm k (hk : k ∈ Finset.range m) :
        K j k ≤ (if k = j then ∑ i ∈ I, ‖c i‖ else 0) + S := by
      split_ifs with heq
      · subst k; simpa [K,mode,phase] using hS
      · have hne : (j:ℤ)-(k:ℤ) ≠ 0 := by omega
        have hk' := Finset.mem_range.mp hk
        have hj' := Finset.mem_range.mp hj
        have habs : ((j:ℤ)-(k:ℤ)).natAbs < m := by omega
        simpa [K] using (Complex.re_le_norm _).trans (modes _ hne habs)
    have htot := Finset.sum_le_sum hterm
    simpa [Finset.sum_add_distrib,hj] using htot
  apply le_of_mul_le_mul_left (a := (m:ℝ)) _ (by exact_mod_cast hm)
  rw [hred]
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using Finset.sum_le_sum hrow

/-- The accumulated error from truncating a sawtooth on a weighted
configuration. Only a usable range of ordinary Fourier modes enters. -/
theorem summed_sawtooth_remainder {ι : Type*} (I : Finset ι) (c : ι → ℂ) (x : ι → ℝ)
    {N J : ℕ} (hN : 0 < N) (hlo : 2^J ≤ N) (hhi : N ≤ 2*2^J)
    {S : ℝ} (hS : 0 ≤ S)
    (modes : ∀ k : ℤ, k ≠ 0 → k.natAbs ≤ N → ‖mode I (fun i => (‖c i‖:ℂ)) x k‖ ≤ S) :
    (N:ℝ)*‖∑ i ∈ I, c i*sawtoothRem N (x i)‖ ≤
      320*(((J:ℝ)+1)*(∑ i ∈ I, ‖c i‖) +2*(N:ℝ)*S) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hweigh i : (N:ℝ)*‖c i*sawtoothRem N (x i)‖ ≤
      320*∑ j ∈ Finset.range (J+1), ‖c i‖*kernel (2^j) (x i) := by
    have hrem := norm_sawtoothRem_le hN (x i)
    have hmaj := dyadic_sawtooth_majorant hN J (by exact_mod_cast hhi) (x i)
    rw [norm_mul, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left hrem hN'.le
    have h2 : (N:ℝ)*‖sawtoothRem N (x i)‖ ≤ 320*∑ j ∈ Finset.range (J+1), kernel (2^j) (x i) :=
      by linarith only [h1,hmaj]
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
    _ ≤ ∑ i ∈ I, 320*∑ j ∈ Finset.range (J+1), ‖c i‖*kernel (2^j) (x i) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hweigh i
    _ = 320*∑ j ∈ Finset.range (J+1), ∑ i ∈ I, ‖c i‖*kernel (2^j) (x i) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 320*∑ j ∈ Finset.range (J+1), ((∑ i ∈ I, ‖c i‖) + (↑(2^j:ℕ):ℝ)*S) :=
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
theorem summed_sawtooth_polynomial {ι : Type*} (I : Finset ι) (c : ι → ℂ) (x : ι → ℝ)
    (N : ℕ) {S : ℝ} (hS : 0 ≤ S)
    (modes : ∀ k : ℤ, k ≠ 0 → k.natAbs ≤ N → ‖mode I c x k‖ ≤ S) :
    ‖∑ i ∈ I, c i*sawtoothFourier N (x i)‖ ≤ 2*S*(1+Real.log N) := by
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
    _ ≤ ∑ k ∈ frequencies N, S*(|(k:ℝ)|)⁻¹ := by
      apply Finset.sum_le_sum
      intro k hk
      have ⟨hk',hmem⟩ := Finset.mem_erase.mp hk
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hmem
      have hnm := modes k hk' (by omega)
      have hkn : 0 < |(k:ℝ)| := abs_pos.mpr (by exact_mod_cast hk')
      have hp : (1:ℝ) ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
      have hd : ‖den k‖ = (2*Real.pi)*|(k:ℝ)| := by
        simp [den, Complex.norm_intCast, Real.pi_pos.le]
      rw [norm_div,hd,← div_eq_mul_inv]
      exact div_le_div₀ hS hnm hkn (by nlinarith only [mul_le_mul_of_nonneg_right hp hkn.le])
    _ = S*(2*(harmonic N:ℝ)) := by rw [← Finset.mul_sum, sum_inverse_freq]
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) hS]

/-- Weighted, finite, quantitative sawtooth discrepancy. -/
theorem sawtooth_bound {ι : Type*} (I : Finset ι) (c : ι → ℂ) (x : ι → ℝ)
    {N J : ℕ} (hN : 0 < N) (hlo : 2^J ≤ N) (hhi : N ≤ 2*2^J)
    {S : ℝ} (hS : 0 ≤ S)
    (modes : ∀ k : ℤ, k ≠ 0 → k.natAbs ≤ N → ‖mode I c x k‖ ≤ S)
    (absModes : ∀ k : ℤ, k ≠ 0 → k.natAbs ≤ N → ‖mode I (fun i => (‖c i‖:ℂ)) x k‖ ≤ S) :
    ‖∑ i ∈ I, c i*(sawtooth (x i):ℂ)‖ ≤
      2*S*(1+Real.log N) +
        320*(((J:ℝ)+1)*(∑ i ∈ I, ‖c i‖)/(N:ℝ) + 2*S) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have he := summed_sawtooth_remainder I c x hN hlo hhi hS absModes
  have hrem : ‖∑ i ∈ I, c i*sawtoothRem N (x i)‖ ≤
      320*(((J:ℝ)+1)*(∑ i ∈ I, ‖c i‖)/(N:ℝ) + 2*S) := by
    apply le_of_mul_le_mul_left (a := (N:ℝ)) _ hN'
    apply he.trans_eq; field_simp
  have heq i : c i*(sawtooth (x i):ℂ) = c i*sawtoothFourier N (x i) + c i*sawtoothRem N (x i) := by
    rw [sawtooth_fourier_expansion N, mul_add]
  simp_rw [heq]
  rw [Finset.sum_add_distrib]
  exact (norm_add_le ..).trans (add_le_add (summed_sawtooth_polynomial I c x N hS modes) hrem)

private theorem phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  simpa [phase] using (phase_difference 0 x).symm

def box (M L : ℕ) :=
  Finset.Ico M (2*M) ×ˢ Finset.Ico L (2*L)

def coeff (a b : ℕ → ℂ) (i : ℕ × ℕ) := a i.1*b i.2

def points (e x : ℝ) (i : ℕ × ℕ) := x/(e*i.1*i.2)

private theorem mode_pos (M L h : ℕ) (e x : ℝ) (a b : ℕ → ℂ) :
    mode (box M L) (coeff a b) (points e x) (h:ℤ) =
      ∑ m ∈ Finset.Ico M (2*M), a m * ∑ l ∈ Finset.Ico L (2*L), shortRow (h*x/e) b m l := by
  simp only [mode,box,Finset.sum_product, coeff,points,Finset.mul_sum,shortRow]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro l _
  rw [← mul_assoc]
  congr 2
  push_cast
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

private theorem mode_neg (M L : ℕ) (k : ℤ) (e x : ℝ) (a b : ℕ → ℂ) :
    mode (box M L) (coeff a b) (points e x) (-k) =
      conj (mode (box M L) (coeff (fun m => conj (a m)) (fun l => conj (b l))) (points e x) k) := by
  simp only [mode,coeff, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
    Int.cast_neg, neg_mul, phase_neg]

/-- A single sawtooth at either endpoint, for the actual nested-sieve parameters. -/
theorem nested_sawtooth {M L : ℕ} {X e x : ℝ}
    (hM : L ≤ M) (hL : 0 < L) (hX : 1 ≤ X) (hlog : 8900 ≤ Real.log X) (he : 1 ≤ e)
    (hecap : e ≤ X^(0.009:ℝ))
    (hlarge : 101*X^(14/29:ℝ) < (M:ℝ)*L)
    (hbal : ((M:ℝ)*L)*M ≤ (X^(14/29:ℝ))^2)
    (hcap : (M:ℝ)*L ≤ X^(0.55:ℝ))
    (hprod : ((M:ℝ)*L)*L ≤ X^(4*(2*(0.55-14/29))/3+0.55:ℝ))
    (hxlo : X/2 ≤ x) (hxhi : x ≤ 2*X)
    (a b : ℕ → ℂ) (ha : ∀ m ∈ Finset.Ico M (2*M), ‖a m‖ ≤ 1)
    (hb : ∀ l ∈ Finset.Ico L (2*L), ‖b l‖ ≤ 1) :
    ‖∑ i ∈ box M L, coeff a b i*(sawtooth (points e x i):ℂ)‖ ≤
      50*(1+Real.log X)*X^(14/29:ℝ) := by
  let B : ℝ := X^(14/29:ℝ)
  let D : ℝ := (M:ℝ)*L
  let N := ⌊D/B⌋₊
  let J := N.log2
  have hXp : 0 < X := by linarith
  have hB : 0 < B := Real.rpow_pos_of_pos hXp _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  change 101*B<D at hlarge
  have h101 : 101 ≤ D/B := (le_div_iff₀ hB).mpr hlarge.le
  have hN100 : 100 ≤ N := Nat.le_floor (by push_cast; linarith)
  have hN : 0 < N := by omega
  have hNr : (0:ℝ)<N := by exact_mod_cast hN
  have hjlo : 2^J ≤ N := Nat.log2_self_le hN.ne'
  have hjhi : N ≤ 2*2^J := by
    simpa only [J, pow_succ, Nat.mul_comm] using (Nat.lt_log2_self (n := N)).le
  have posmode (a b : ℕ → ℂ) (ha : ∀ m ∈ Finset.Ico M (2*M), ‖a m‖ ≤ 1)
      (hb : ∀ l ∈ Finset.Ico L (2*L), ‖b l‖ ≤ 1)
      (k : ℕ) (hk : 0 < k) (hkb : k ≤ N) :
      ‖mode (box M L) (coeff a b) (points e x) (k:ℤ)‖ ≤ 26*B := by
    rw [mode_pos]
    exact nested_rectangle_amplitude hM hL hX he hecap (by linarith only [hlarge,hB])
      hbal hcap hprod hk hkb hxlo hxhi a b ha hb
  have modes (a b : ℕ → ℂ) (ha : ∀ m ∈ Finset.Ico M (2*M), ‖a m‖ ≤ 1)
      (hb : ∀ l ∈ Finset.Ico L (2*L), ‖b l‖ ≤ 1)
      (k : ℤ) (hk : k ≠ 0) (hkb : k.natAbs ≤ N) :
      ‖mode (box M L) (coeff a b) (points e x) k‖ ≤ 26*B := by
    cases k with
    | ofNat k =>
      have hz : k ≠ 0 := fun hk0 => hk (by simp [hk0])
      exact posmode a b ha hb k (Nat.pos_of_ne_zero hz) hkb
    | negSucc k =>
      change ‖mode _ _ _ (-((k+1:ℕ):ℤ))‖ ≤ _
      rw [mode_neg,Complex.norm_conj]
      exact posmode _ _ (by simpa only [Complex.norm_conj]) (by simpa only [Complex.norm_conj])
        _ (by omega) hkb
  have hadj : (fun i => (‖coeff a b i‖:ℂ)) =
      coeff (fun m => (‖a m‖:ℂ)) (fun l => (‖b l‖:ℂ)) := by
    funext i; simp [coeff]
  have hsum := sawtooth_bound (box M L) (coeff a b) (points e x) hN hjlo hjhi
    (by positivity : 0 ≤ 26*B) (modes a b ha hb) (by
      rw [hadj]
      apply modes
      · simpa only [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)] using ha
      · simpa only [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)] using hb)
  have hmass : (∑ i ∈ box M L, ‖coeff a b i‖) ≤ D := by
    calc
      _ ≤ ∑ _i ∈ box M L, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hm,hl⟩ := Finset.mem_product.mp hi
        exact (norm_mul ..).le.trans (mul_le_one₀ (ha _ hm) (norm_nonneg _) (hb _ hl))
      _ = D := by simp [box,D,two_mul]
  have hnle : (N:ℝ) ≤ D/B := Nat.floor_le (div_nonneg hD hB.le)
  have hnr100 : (100:ℝ) ≤ N := by exact_mod_cast hN100
  have hDN : D/(N:ℝ) ≤ 1.01*B := by
    have h : D < ((N:ℝ)+1)*B := (div_lt_iff₀ hB).mp (Nat.lt_floor_add_one _)
    rw [div_le_iff₀ hNr]
    nlinarith only [h, mul_le_mul_of_nonneg_right hnr100 hB.le]
  have hNp : (N:ℝ) ≤ X^(0.07:ℝ) := by
    refine hnle.trans ((div_le_iff₀ hB).mpr ?_)
    dsimp [D,B]
    rw [← Real.rpow_add hXp]
    exact hcap.trans (Real.rpow_le_rpow_of_exponent_le hX (by norm_num))
  have hlogN : Real.log N ≤ 0.07*Real.log X := by
    simpa [Real.log_rpow hXp] using Real.log_le_log hNr hNp
  have blog : 0.6 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlogJ : (J:ℝ) ≤ 0.12*Real.log X := by
    have hpow : (2:ℝ)^J ≤ N := by exact_mod_cast hjlo
    have hl := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hl
    linarith only [hl,hlogN,mul_le_mul_of_nonneg_left blog (Nat.cast_nonneg J),hlog]
  have hm2 : (∑ i ∈ box M L, ‖coeff a b i‖)/(N:ℝ) ≤ 1.01*B :=
    (div_le_div_of_nonneg_right hmass hNr.le).trans hDN
  have hmain := mul_le_mul_of_nonneg_left (add_le_add_left hlogN 1)
    (by positivity : 0 ≤ 2*(26*B))
  have herr := mul_le_mul (add_le_add_right hlogJ 1) hm2 (by positivity)
    (by linarith : 0 ≤ 1+0.12*Real.log X)
  change _ ≤ 50*(1+Real.log X)*B
  apply hsum.trans
  rw [mul_div_assoc]
  calc
    _ ≤ 2*(26*B)*(1+0.07*Real.log X) +
         320*((0.12*Real.log X+1)*(1.01*B) + 2*(26*B)) := by
      apply add_le_add
      · simpa only [add_comm] using hmain
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply add_le_add_left
        simpa only [add_comm] using herr
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hlog hB.le,hB]

private theorem ordered_floor_rectangle {M L e : ℕ} {X u v : ℝ}
    (hM : L ≤ M) (hL : 0 < L) (hX : 1 ≤ X) (hlog : 8900 ≤ Real.log X) (he : 1 ≤ e)
    (hecap : (e:ℝ) ≤ X^(0.009:ℝ))
    (hbal : ((M:ℝ)*L)*M ≤ (X^(14/29:ℝ))^2)
    (hcap : (M:ℝ)*L ≤ X^(0.55:ℝ))
    (hprod : ((M:ℝ)*L)*L ≤ X^(4*(2*(0.55-14/29))/3+0.55:ℝ))
    (hu : X/2 ≤ u ∧ u ≤ 2*X) (hv : X/2 ≤ v ∧ v ≤ 2*X)
    (a b : ℕ → ℂ) (ha : ∀ m ∈ Finset.Ico M (2*M), ‖a m‖ ≤ 1)
    (hb : ∀ l ∈ Finset.Ico L (2*L), ‖b l‖ ≤ 1) :
    ‖∑ m ∈ Finset.Ico M (2*M), ∑ l ∈ Finset.Ico L (2*L),
      a m * b l * (remainder u v (e*m*l) : ℂ)‖ ≤ 100*(1+Real.log X)*X^(14/29:ℝ) := by
  by_cases hlarge : 101*X^(14/29:ℝ) < (M:ℝ)*L
  · have endpoint x (hx : X/2 ≤ x ∧ x ≤ 2*X) := nested_sawtooth hM hL hX hlog
      (by exact_mod_cast he) hecap hlarge hbal hcap hprod hx.1 hx.2 a b ha hb
    have heq :
        (∑ m ∈ Finset.Ico M (2*M), ∑ l ∈ Finset.Ico L (2*L),
            a m * b l * (remainder u v (e*m*l):ℂ)) =
        (∑ i ∈ box M L, coeff a b i*(sawtooth (points e u i):ℂ)) -
        ∑ i ∈ box M L, coeff a b i*(sawtooth (points e v i):ℂ) := by
      rw [← Finset.sum_sub_distrib,box,Finset.sum_product]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro l _
      simp only [points,coeff,← mul_sub,← Complex.ofReal_sub,remainder_eq_fract,sawtooth]
      congr 2; ring
    rw [heq]
    apply (norm_sub_le ..).trans
    linarith only [add_le_add (endpoint u hu) (endpoint v hv)]
  · apply (trivial_rectangle M L e u v a b ha hb).trans
    have hB : 0 ≤ X^(14/29:ℝ) := Real.rpow_nonneg (by linarith) _
    exact (le_of_not_gt hlarge).trans (mul_le_mul_of_nonneg_right (by linarith) hB)

/-- The concrete rectangle bound of the nested small-sieve section (line 43)
with either ordering of the dyadic axes. Endpoints are real, so the floor
convention also handles endpoints divisible by a modulus. -/
theorem nested_floor_rectangle {M L e : ℕ} {X u v : ℝ}
    (hM : 0 < M) (hL : 0 < L) (hX : 1 ≤ X) (hlog : 8900 ≤ Real.log X) (he : 1 ≤ e)
    (hecap : (e:ℝ) ≤ X^(0.009:ℝ))
    (hbal : ((M:ℝ)*L)*(max M L:ℕ) ≤ (X^(14/29:ℝ))^2)
    (hcap : (M:ℝ)*L ≤ X^(0.55:ℝ))
    (hprod : ((M:ℝ)*L)*M ≤ X^(4*(2*(0.55-14/29))/3+0.55:ℝ))
    (hu : X/2 ≤ u ∧ u ≤ 2*X) (hv : X/2 ≤ v ∧ v ≤ 2*X)
    (a b : ℕ → ℂ) (ha : ∀ m ∈ Finset.Ico M (2*M), ‖a m‖ ≤ 1)
    (hb : ∀ l ∈ Finset.Ico L (2*L), ‖b l‖ ≤ 1) :
    ‖∑ m ∈ Finset.Ico M (2*M), ∑ l ∈ Finset.Ico L (2*L),
      a m * b l * (remainder u v (e*m*l) : ℂ)‖ ≤ 100*(1+Real.log X)*X^(14/29:ℝ) := by
  rcases le_total L M with hlm | hml
  · rw [max_eq_left hlm] at hbal
    exact ordered_floor_rectangle hlm hL hX hlog he hecap hbal hcap
      ((mul_le_mul_of_nonneg_left (by exact_mod_cast hlm) (by positivity)).trans hprod)
      hu hv a b ha hb
  · rw [max_eq_right hml] at hbal
    rw [mul_comm (M:ℝ) (L:ℝ)] at hbal hcap hprod
    have h := ordered_floor_rectangle hml hM hX hlog he hecap hbal hcap hprod hu hv b a hb ha
    rw [Finset.sum_comm]
    convert h using 2
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro m _
    rw [mul_comm (a m) (b l), mul_right_comm (e:ℝ) (m:ℝ) (l:ℝ)]

end
end LegendreP2.Bilinear
