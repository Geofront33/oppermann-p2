import OppermannP2.Analytic.HeadTail.MonotoneGateReciprocalAudit

namespace OppermannP2.OddReciprocalPhase

open Finset Real LegendreP2.Bilinear
open MonotoneGateCauchyAudit (gate_cauchy)
open scoped ComplexConjugate

private theorem odd_second_difference {x C : ℝ} (hx : 0 < x) :
    (C / (x + 4) - C / (x + 2)) - (C / (x + 2) - C / x) =
      8 * C / (x * (x + 2) * (x + 4)) := by
  have hx2 : x + 2 ≠ 0 := by positivity
  have hx4 : x + 4 ≠ 0 := by positivity
  field_simp [hx.ne', hx2, hx4]
  ring

/-- The reciprocal phase estimate uses the full box scale, also for
subintervals whose left endpoint moves. -/
theorem reciprocal_interval {P U T : ℕ} (hP : 0 < P) (hU : P ≤ U) (hT : T ≤ 2*P)
    {C : ℝ} (hC : 0 < C) :
    ‖∑ j ∈ Ico U T, phase (C/(2*(j:ℝ)+1))‖ ≤
      32*sqrt (C/(2*(P:ℝ))) + 8*(2*(P:ℝ))/sqrt (C/(2*(P:ℝ))) := by
  by_cases ht : U ≤ T
  · let M : ℝ := 2*(P:ℝ)
    let lam := C/M^3
    have hm : 0 < M := by dsimp [M]; positivity
    have hl : 0 < lam := by dsimp [lam]; positivity
    let f : ℕ → ℝ := fun j => C/(2*(j:ℝ)+1)
    have hdiff (j : ℕ) (hj : U-1 < j) (hj' : j < T-1) :
        lam ≤ f (j+1+1) - f (j+1) - (f (j+1) - f j) ∧
        f (j+1+1) - f (j+1) - (f (j+1) - f j) ≤ 8*lam := by
      let x : ℝ := 2*(j:ℝ)+1
      have ml : M ≤ x := by
        have h : (P:ℝ) ≤ j := by exact_mod_cast (show P ≤ j by omega)
        dsimp [M, x]
        linarith
      have mu : x+3 ≤ 2*M := by
        have h : (j:ℝ)+2 ≤ 2*(P:ℝ) := by exact_mod_cast (show j+2 ≤ 2*P by omega)
        dsimp [M, x]
        linarith
      have xp := hm.trans_le ml
      have identity : f (j+1+1) - f (j+1) - (f (j+1) - f j) =
          8*C/(x*(x+2)*(x+4)) := by
        have h := odd_second_difference (C:=C) xp
        convert h using 1
        simp only [f,x,Nat.cast_add,Nat.cast_one]
        ring
      rw [identity]
      have prodlo : M^3 ≤ x*(x+2)*(x+4) := by
        calc
          _ = M*M*M := by ring
          _ ≤ _ := by gcongr <;> linarith
      have prodhi : x*(x+2)*(x+4) ≤ 8*M^3 := by
        have pair : (x+2)*(x+4) ≤ (2*M-1)*(2*M+1) :=
          mul_le_mul (by linarith only [mu]) (by linarith only [mu])
            (by positivity) (by linarith only [mu,xp])
        have square : (2*M-1)*(2*M+1) ≤ (2*M)^2 := by nlinarith
        calc
          _ = x*((x+2)*(x+4)) := by ring
          _ ≤ (2*M)*(2*M)^2 :=
            mul_le_mul (by linarith only [mu]) (pair.trans square) (by positivity) (by positivity)
          _ = _ := by ring
      constructor
      · unfold lam
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [mul_le_mul_of_nonneg_left prodhi hC.le]
      · unfold lam
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [mul_le_mul_of_nonneg_left prodlo (show 0 ≤ 8*C by positivity)]
    have bound := Salt.ExpSum.vdC_second_derivative (f := f)
      (a := U-1) (b := T-1) (c := 8) (by omega) hl (by norm_num)
      (fun j hj hj' => (hdiff j hj hj').1) (fun j hj hj' => (hdiff j hj hj').2)
    have range : Ioc (U-1) (T-1) = Ico U T := by
      ext x
      simp only [mem_Ioc,mem_Ico]
      omega
    rw [range] at bound
    have len : (↑(T-1):ℝ) - (↑(U-1):ℝ) ≤ M/2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      have htR : (T:ℝ) ≤ 2*(P:ℝ) := by exact_mod_cast hT
      have huR : (P:ℝ) ≤ U := by exact_mod_cast hU
      unfold M
      push_cast
      linarith
    obtain coarse : ‖∑ j ∈ Ico U T, phase (f j)‖ ≤
        8*(8*(M/2)*sqrt lam+1/sqrt lam) := bound.trans (by gcongr)
    let z := sqrt (C/M)
    have zp : 0 < z := sqrt_pos.mpr (div_pos hC hm)
    have zsq : z^2 = C/M := sq_sqrt (by positivity)
    have identify : (z/M)^2 = lam := by rw [div_pow,zsq]; unfold lam; field_simp
    have sqrt_lam : sqrt lam = z/M := by rw [← identify, sqrt_sq (by positivity)]
    rw [sqrt_lam] at coarse
    change ‖∑ j ∈ Ico U T, phase (f j)‖ ≤ 32*z+8*M/z
    exact coarse.trans_eq (by field_simp; ring)
  · have empty : Ico U T = ∅ := by
      ext j
      simp only [mem_Ico, notMem_empty, iff_false]
      omega
    rw [empty, sum_empty, norm_zero]
    positivity

/-- Restricting to the odd progression preserves the positive term of
the reciprocal phase bound and halves its inverse term. -/
theorem reciprocal_cut {P T : ℕ} (hP : 0 < P) (hT : T ≤ 2*P)
    {C : ℝ} (hC : 0 < C) :
    ‖∑ j ∈ Ico P T, phase (C/(2*(j:ℝ)+1))‖ ≤
      32*sqrt (C/(2*(P:ℝ))) + 8*(2*(P:ℝ))/sqrt (C/(2*(P:ℝ))) :=
  reciprocal_interval hP le_rfl hT hC

private theorem sum_reversed_interval {α : Type*} [AddCommMonoid α] (f : ℕ → α)
    {n T : ℕ} (hn : n ≤ T) :
    (∑ i ∈ range n, f (T-1-i)) = ∑ j ∈ Ico (T-n) T, f j := by
  refine sum_nbij' (fun i => T-1-i) (fun j => T-1-j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_range,mem_Ico] at hi ⊢
    omega
  · intro j hj
    simp only [mem_range,mem_Ico] at hj ⊢
    omega
  · intro i hi
    simp only [mem_range] at hi
    omega
  · intro j hj
    simp only [mem_Ico] at hj
    omega
  · intro i _
    rfl

/-- A nonnegative increasing multiplier can use the same suffix bound
as the unweighted sum. Reversing the interval turns the multiplier
into a nonnegative decreasing sequence for Abel summation. -/
theorem weighted_interval_of_suffix {U T : ℕ} {B : ℝ} (B0 : 0 ≤ B)
    (z : ℕ → ℂ) (w : ℕ → ℝ) (w0 : ∀ j, 0 ≤ w j) (inc : Monotone w) (cap : w (T-1) ≤ 1)
    (suffix : ∀ V, U ≤ V → V ≤ T → ‖∑ j ∈ Ico V T, z j‖ ≤ B) :
    ‖∑ j ∈ Ico U T, w j • z j‖ ≤ B := by
  by_cases ht : U ≤ T
  · let n := T-U
    let f (i : ℕ) := z (T-1-i)
    let b (i : ℕ) := w (T-1-i)
    have anti : Antitone b := fun _ _ hij => inc (Nat.sub_le_sub_left hij _)
    have b0 (i : ℕ) : 0 ≤ b i := w0 _
    have prefixBound (k : ℕ) (hk : k ≤ n) : ‖∑ j ∈ range k, f j‖ ≤ B := by
      dsimp [f]
      rw [sum_reversed_interval z (by omega)]
      exact suffix (T-k) (by omega) (by omega)
    have parts := Finset.sum_range_by_parts b f n
    have top : ‖b (n-1) • ∑ i ∈ range n, f i‖ ≤ b (n-1)*B := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (b0 _)]
      exact mul_le_mul_of_nonneg_left (prefixBound n le_rfl) (b0 _)
    have rest : ‖∑ i ∈ range (n-1), (b (i+1)-b i) • ∑ j ∈ range (i+1), f j‖ ≤
        (b 0-b (n-1))*B := by
      calc
        _ ≤ ∑ i ∈ range (n-1), ‖(b (i+1)-b i) • ∑ j ∈ range (i+1), f j‖ :=
          norm_sum_le _ _
        _ ≤ ∑ i ∈ range (n-1), (b i-b (i+1))*B := by
          apply sum_le_sum
          intro i hi
          have earlier : b (i+1) ≤ b i := anti (Nat.le_succ _)
          rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr earlier),neg_sub]
          exact mul_le_mul_of_nonneg_left (prefixBound (i+1) (by have := mem_range.mp hi; omega)) (sub_nonneg.mpr earlier)
        _ = _ := by rw [←sum_mul,Finset.sum_range_sub' b (n-1)]
    have reverse : (∑ j ∈ range n, b j • f j) = ∑ j ∈ Ico U T, w j • z j := by
      have eq := sum_reversed_interval (fun j => w j • z j) (n:=n) (T:=T) (Nat.sub_le T U)
      simpa only [f,b,n,Nat.sub_sub_self ht] using eq
    rw [←reverse,parts]
    calc
      _ ≤ b (n-1)*B+(b 0-b (n-1))*B := (norm_sub_le _ _).trans (add_le_add top rest)
      _ = b 0*B := by ring
      _ ≤ B := mul_le_of_le_one_left B0 (by simpa only [b,Nat.sub_zero] using cap)
  · have empty : Ico U T = ∅ := by
      ext j
      simp only [mem_Ico,notMem_empty,iff_false]
      omega
    simpa [empty] using B0

/-- A subinterval and any increasing normalized multiplier preserve
both constants, including when the reciprocal phase has negative sign. -/
theorem weighted_reciprocal_interval {P U T : ℕ} (hP : 0 < P) (hU : P ≤ U) (hT : T ≤ 2*P)
    {C : ℝ} (hC : C ≠ 0) (w : ℕ → ℝ) (w0 : ∀ j, 0 ≤ w j) (inc : Monotone w) (cap : w (T-1) ≤ 1) :
    ‖∑ j ∈ Ico U T, w j • phase (C/(2*(j:ℝ)+1))‖ ≤
      32*sqrt (|C|/(2*(P:ℝ)))+8*(2*(P:ℝ))/sqrt (|C|/(2*(P:ℝ))) := by
  apply weighted_interval_of_suffix (by positivity) _ w w0 inc cap
  intro V hV _
  have positive := reciprocal_interval hP (hU.trans hV) hT (abs_pos.mpr hC)
  rcases lt_or_gt_of_ne hC with neg | pos
  · have evenNorm : ∀ x : ℝ, phase (-x) = conj (phase x) := by
      intro x
      have zero : phase 0 = 1 := by simp [phase]
      simpa only [zero_sub,zero,one_mul] using (phase_difference 0 x).symm
    have negPhase (j : ℕ) : phase ((-C)/(2*(j:ℝ)+1)) = conj (phase (C/(2*(j:ℝ)+1))) := by
      rw [neg_div,evenNorm]
    calc
      _ = ‖conj (∑ j ∈ Ico V T, phase (C/(2*(j:ℝ)+1)))‖ := (Complex.norm_conj _).symm
      _ = ‖∑ j ∈ Ico V T, phase ((-C)/(2*(j:ℝ)+1))‖ := by rw [map_sum]; simp_rw [negPhase]
      _ ≤ _ := by simpa only [abs_of_neg neg] using positive
  · simpa only [abs_of_pos pos] using positive

/-- The cutoff preserves the number of odd positions under equal phase. -/
theorem zero_cut_norm {P T : ℕ} (hT : T ≤ 2*P) :
    ‖∑ j ∈ Ico P T, phase (0/(2*(j:ℝ)+1))‖ ≤ P := by
  have len : T-P ≤ P := by omega
  simpa [phase, Nat.card_Ico] using len

/-- Cauchy on the actual odd progression, using its consecutive index. -/
theorem phase_gate_cauchy {ι : Type*} {P T : ℕ} (I : Finset ℕ) (J : Finset ι)
    (support : I ⊆ Ico P T) (a : ℕ → ℂ) (b : ι → ℂ) (cutoff : ι → ℕ)
    (frequency : ι → ℝ) :
    ‖∑ m ∈ I, a m * ∑ j ∈ J, if m < cutoff j then b j * phase (frequency j / (2*(m:ℝ)+1)) else 0‖ ^ 2 ≤
      (∑ m ∈ I, ‖a m‖ ^ 2) * ∑ j ∈ J, ∑ k ∈ J,
        ‖b j‖ * ‖b k‖ *
          ‖∑ m ∈ Ico P (min T (min (cutoff j) (cutoff k))),
            phase ((frequency j - frequency k) / (2*(m:ℝ)+1))‖ := by
  have bound := gate_cauchy I J support a b cutoff (fun m j => phase (frequency j / (2*(m:ℝ)+1)))
  simpa only [phase_difference, ← sub_div] using bound

/-- Odd physical moduli can be reindexed once before the Cauchy expansion. -/
theorem physical_phase_gate_cauchy {ι : Type*} {P : ℕ} (I : Finset ℕ) (J : Finset ι)
    (support : I ⊆ Ico (2*P) (4*P)) (odd : ∀ m ∈ I, Odd m)
    (a : ℕ → ℂ) (b : ι → ℂ) (cutoff : ι → ℕ) (frequency : ι → ℝ) :
    ‖∑ m ∈ I, a m * ∑ j ∈ J, if m < cutoff j then b j * phase (frequency j / m) else 0‖ ^ 2 ≤
      (∑ m ∈ I, ‖a m‖ ^ 2) * ∑ j ∈ J, ∑ k ∈ J,
        ‖b j‖ * ‖b k‖ *
          ‖∑ m ∈ Ico P (min (2*P) (min (cutoff j/2) (cutoff k/2))),
            phase ((frequency j - frequency k) / (2*(m:ℝ)+1))‖ := by
  let oddPoint : ℕ ↪ ℕ := ⟨fun j => 2*j+1, by
    intro j k h
    change 2*j+1 = 2*k+1 at h
    omega⟩
  let K := (Ico P (2*P)).filter fun j => oddPoint j ∈ I
  have indices : K.map oddPoint = I := by
    ext m
    constructor
    · intro hm
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hm
      exact (mem_filter.mp hj).2
    · intro hm
      obtain ⟨j, rfl⟩ := odd m hm
      have hbox := mem_Ico.mp (support hm)
      refine mem_map.mpr ⟨j, mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩, hm⟩, rfl⟩
      · omega
      · omega
  have gate (j c : ℕ) : 2*j+1 < c ↔ j < c/2 := by omega
  have bound := phase_gate_cauchy K J (filter_subset ..) (fun j => a (oddPoint j))
    b (fun i => cutoff i/2) frequency
  have point (j : ℕ) : oddPoint j = 2*j+1 := rfl
  rw [←indices, sum_map, sum_map]
  simpa only [point, Nat.cast_add, Nat.cast_mul,
    Nat.cast_one, Nat.cast_ofNat, gate] using bound

#print axioms reciprocal_cut
#print axioms weighted_reciprocal_interval
#print axioms zero_cut_norm
#print axioms phase_gate_cauchy
#print axioms physical_phase_gate_cauchy

end OppermannP2.OddReciprocalPhase
