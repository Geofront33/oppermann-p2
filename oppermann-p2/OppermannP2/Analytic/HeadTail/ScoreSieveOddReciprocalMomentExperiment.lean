import OppermannP2.Analytic.HeadTail.ScoreSievePrefixPairDensityExperiment

/-! The long Cauchy norm pays exactly one quarter of the reciprocal
moment on an even-based dyadic odd box. No prime estimates are needed. -/

namespace OppermannP2.ScoreSieveOddReciprocalMomentExperiment

open Finset
open scoped BigOperators

private theorem telescoping (F : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (F i-F (i+1))) = F 0-F n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; ring

private theorem neighbour_reciprocal {x : ℝ} (xp : 1 < x) :
    1/x^2 ≤ (1/(x-1)-1/(x+1))/2 := by
  have d : 0 < x^2-1 := by nlinarith only [xp,sq_nonneg (x-1)]
  calc
    _ ≤ 1/(x^2-1) := div_le_div_of_nonneg_left (by norm_num) d (by linarith)
    _ = _ := by field_simp [show x-1 ≠ 0 by linarith,show x+1 ≠ 0 by linarith]; ring

/-- This formulation also applies to an arbitrary actual support
projected onto the same even-based dyadic box. -/
theorem odd_square_reciprocal_sum (S : Finset ℕ) {M : ℕ} (mp : 0 < M) (even : Even M)
    (support : ∀ m ∈ S, M ≤ m ∧ m < 2*M ∧ Odd m) :
    (∑ m ∈ S, 1/(m:ℝ)^2) ≤ 1/(4*(M:ℝ)) := by
  obtain ⟨n,hn⟩ := even
  have M_eq : M=2*n := by omega
  have np : 0 < n := by omega
  let f (k : ℕ) := M+2*k+1
  let G (k : ℕ) := 1/((M:ℝ)+2*k)
  have subset : S ⊆ (range n).image f := by
    intro m hm
    obtain ⟨low,hi,u,mu⟩ := support m hm
    apply mem_image.mpr
    refine ⟨u-n,mem_range.mpr (by omega),?_⟩
    unfold f
    omega
  have injective (i : ℕ) (_ : i ∈ range n) (j : ℕ) (_ : j ∈ range n) (h : f i=f j) : i=j := by
    dsimp [f] at h
    omega
  have point (i : ℕ) : 1/(f i:ℝ)^2 ≤ (G i-G (i+1))/2 := by
    have x : 1 < (f i:ℝ) := by
      have : 1 < f i := by unfold f; omega
      exact_mod_cast this
    have g1 : (f i:ℝ)-1 = (M:ℝ)+2*i := by unfold f; push_cast; ring
    have g2 : (f i:ℝ)+1 = (M:ℝ)+2*(↑(i+1):ℝ) := by unfold f; push_cast; ring
    simpa only [g1,g2,G] using neighbour_reciprocal x
  calc
    _ ≤ ∑ m ∈ (range n).image f,1/(m:ℝ)^2 :=
      sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => by positivity)
    _ = ∑ i ∈ range n,1/(f i:ℝ)^2 := by rw [sum_image injective]
    _ ≤ ∑ i ∈ range n,(G i-G (i+1))/2 := sum_le_sum fun i _ => point i
    _ = (G 0-G n)/2 := by rw [←sum_div,telescoping]
    _ = _ := by
      unfold G
      have cast : (M:ℝ)=2*(n:ℝ) := by exact_mod_cast M_eq
      have p : (0:ℝ)<M := by exact_mod_cast mp
      rw [Nat.cast_zero,mul_zero,add_zero,←cast]
      field_simp [p.ne']
      ring

/-- Quotient boxes need not start at an even integer. The same bound
applies, with only one exceptional endpoint to pay separately. -/
theorem odd_square_reciprocal_sum_general (S : Finset ℕ) {M : ℕ} (mp : 2 ≤ M)
    (support : ∀ m ∈ S, M ≤ m ∧ m < 2*M ∧ Odd m) :
    (∑ m ∈ S, 1/(m:ℝ)^2) ≤ 1/(2*(M:ℝ)) := by
  have Mr : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  by_cases ev : Even M
  · exact (odd_square_reciprocal_sum S (by omega) ev support).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [Mr]))
  have od := Nat.not_even_iff_odd.mp ev
  obtain ⟨t,ht⟩ := od
  have M3 : 3 ≤ M := by omega
  have M3R : (3:ℝ) ≤ M := by exact_mod_cast M3
  have ep : Even (M-1) := ⟨t,by omega⟩
  let T := S.erase (2*M-1)
  have suppT : ∀ m∈T, M-1 ≤ m ∧ m < 2*(M-1) ∧ Odd m := by
    intro m hm
    obtain ⟨ne,mem⟩ := mem_erase.mp hm
    obtain ⟨lo,hi,od⟩ := support m mem
    obtain ⟨u,hu⟩ := od
    exact ⟨by omega,by omega,⟨u,hu⟩⟩
  have after := odd_square_reciprocal_sum T (by omega) ep suppT
  have split : (∑ m∈S,1/(m:ℝ)^2) ≤ (∑ m∈T,1/(m:ℝ)^2) + 1/((2*M-1:ℕ):ℝ)^2 := by
    by_cases mem : 2*M-1∈S
    · exact le_of_eq (sum_erase_add S (fun m=>1/(m:ℝ)^2) mem).symm
    · unfold T
      rw [erase_eq_of_notMem mem]
      exact le_add_of_nonneg_right (by positivity)
  have castM : ((M-1:ℕ):ℝ)=(M:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have cast2 : ((2*M-1:ℕ):ℝ)=2*(M:ℝ)-1 := by
    rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  have w1 : 1/(4*((M:ℝ)-1))≤3/(8*(M:ℝ)) := by
    apply (div_le_div_iff₀ (by linarith only [M3R]) (by positivity)).mpr
    linarith only [M3R]
  have w2 : 1/(2*(M:ℝ)-1)^2 ≤ 1/(8*(M:ℝ)) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have z : 0 ≤ ((M:ℝ)-3)*(4*(M:ℝ)) := mul_nonneg (by linarith only [M3R]) (by positivity)
    nlinarith only [z]
  calc
    _ ≤ _ := split
    _ ≤ 1/(4*((M:ℝ)-1)) + 1/(2*(M:ℝ)-1)^2 := by rw [cast2]; exact add_le_add (by simpa [castM] using after) le_rfl
    _ ≤ 3/(8*(M:ℝ)) + 1/(8*(M:ℝ)) := add_le_add w1 w2
    _ = _ := by ring

#print axioms odd_square_reciprocal_sum
#print axioms odd_square_reciprocal_sum_general

end OppermannP2.ScoreSieveOddReciprocalMomentExperiment
