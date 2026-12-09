import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.NatAbs

/-! Inverse-square-root sums on separated integer progressions. -/

namespace OppermannP2.DeterminantSpacing

open Finset Real
open scoped BigOperators

private theorem inverse_root_step (j : ℕ) :
    1/sqrt ((j:ℝ)+1) ≤ 2*(sqrt ((j:ℝ)+1)-sqrt j) := by
  let x := sqrt ((j:ℝ)+1)
  let y := sqrt j
  have xp : 0 < x := sqrt_pos.mpr (by positivity)
  have xy : y ≤ x := sqrt_le_sqrt (by linarith)
  have square_x : x^2 = (j:ℝ)+1 := sq_sqrt (by positivity)
  have square_y : y^2 = j := sq_sqrt (by positivity)
  have product : (x-y)*(x+y) = 1 := by nlinarith only [square_x,square_y]
  have bound := mul_le_mul_of_nonneg_left (show x+y ≤ 2*x by linarith) (sub_nonneg.mpr xy)
  apply (div_le_iff₀ xp).mpr
  linarith only [product,bound]

private theorem sum_inverse_root (k : ℕ) :
    (∑ j ∈ range k, 1/sqrt ((j:ℝ)+1)) ≤ 2*sqrt k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [sum_range_succ,Nat.cast_succ]
      linarith only [ih,inverse_root_step k]

private theorem sum_inverse_root_grid (N K : ℕ) (np : 0 < N) :
    (∑ j ∈ range K, 1/sqrt (1+(N:ℝ)*j)) ≤ 1+2*sqrt ((K:ℝ)/N) := by
  cases K with
  | zero => simp
  | succ k =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero,mul_zero,add_zero,sqrt_one,div_one,Nat.cast_succ]
    have npR : (0:ℝ) < N := by exact_mod_cast np
    have hp (j : ℕ) : 1/sqrt (1+(N:ℝ)*((j:ℝ)+1)) ≤
        (1/sqrt N)*(1/sqrt ((j:ℝ)+1)) := by
      calc
        _ ≤ 1/sqrt ((N:ℝ)*((j:ℝ)+1)) := by
          apply div_le_div_of_nonneg_left (by norm_num) (sqrt_pos.mpr (by positivity))
          apply sqrt_le_sqrt
          linarith
        _ = _ := by rw [sqrt_mul npR.le,one_div_mul_one_div]
    have gain :
        (∑ j ∈ range k, 1/sqrt (1+(N:ℝ)*((j:ℝ)+1))) ≤ 2*sqrt ((k:ℝ)/N) := by
      calc
        _ ≤ ∑ j ∈ range k, (1/sqrt N)*(1/sqrt ((j:ℝ)+1)) := sum_le_sum fun j _ => hp j
        _ = (1/sqrt N)*(∑ j ∈ range k, 1/sqrt ((j:ℝ)+1)) := by rw [mul_sum]
        _ ≤ (1/sqrt N)*(2*sqrt k) := mul_le_mul_of_nonneg_left (sum_inverse_root k) (by positivity)
        _ = _ := by rw [sqrt_div (Nat.cast_nonneg _)]; ring
    have increase : sqrt ((k:ℝ)/N) ≤ sqrt (((k:ℝ)+1)/N) := by gcongr; linarith
    linarith only [gain,increase]

/-- Each element after the first costs no more than the corresponding term
of the inverse square root progression of step N. -/
theorem spaced_inverse_root (A : Finset ℕ) {N K : ℕ} (np : 0 < N) (count : A.card ≤ K)
    (positive : ∀ a ∈ A, 0 < a)
    (gap : ∀ a ∈ A, ∀ b ∈ A, a < b → a+N ≤ b) :
    (∑ a ∈ A, 1/sqrt (a:ℝ)) ≤ 1+2*sqrt ((K:ℝ)/N) := by
  let e := A.orderEmbOfFin rfl
  have inside (j : Fin A.card) : e j ∈ A := A.orderEmbOfFin_mem rfl j
  have rank (j : ℕ) (hj : j < A.card) : 1+N*j ≤ e ⟨j,hj⟩ := by
    induction j with
    | zero =>
      simpa using Nat.succ_le_of_lt (positive _ (inside ⟨0,hj⟩))
    | succ j ih =>
      have old : j < A.card := Nat.lt_of_succ_lt hj
      have lt : e ⟨j,old⟩ < e ⟨j+1,hj⟩ := e.strictMono (by exact Nat.lt_succ_self j)
      calc
        _ = (1+N*j)+N := by rw [Nat.mul_succ]; omega
        _ ≤ e ⟨j,old⟩+N := Nat.add_le_add_right (ih old) N
        _ ≤ _ := gap _ (inside _) _ (inside _) lt
  calc
    _ = ∑ j : Fin A.card, 1/sqrt (e j:ℝ) := by
      conv_lhs => rw [← A.map_orderEmbOfFin_univ rfl, sum_map]
      rfl
    _ ≤ ∑ j : Fin A.card, 1/sqrt (1+(N:ℝ)*(j:ℕ)) := by
      apply sum_le_sum
      intro j _
      apply div_le_div_of_nonneg_left (by norm_num) (sqrt_pos.mpr (by positivity))
      apply sqrt_le_sqrt
      exact_mod_cast rank j j.isLt
    _ = ∑ j ∈ range A.card, 1/sqrt (1+(N:ℝ)*j) := Fin.sum_univ_eq_sum_range (fun j : ℕ => (1:ℝ)/sqrt (1+(N:ℝ)*(j:ℝ))) A.card
    _ ≤ ∑ j ∈ range K, 1/sqrt (1+(N:ℝ)*j) :=
      sum_le_sum_of_subset_of_nonneg (range_mono count) (fun j _ _ => by positivity)
    _ ≤ _ := sum_inverse_root_grid N K np

/-- For one sign, the positive values of an affine integer determinant
form a separated set, even when the frequencies omit arbitrary terms. -/
theorem affine_pos_inverse_root (U : Finset ℕ) {N K : ℕ} {c s : ℤ}
    (np : 0 < N) (stride : N ≤ s.natAbs) (card : U.card ≤ K)
    (pos : ∀ j ∈ U, 0 < c+s*(j:ℤ)) :
    (∑ j ∈ U, 1/sqrt ((c+s*(j:ℤ)).toNat:ℝ)) ≤ 1+2*sqrt ((K:ℝ)/N) := by
  let f (j : ℕ) := (c+s*(j:ℤ)).toNat
  let A := U.image f
  have back (j : ℕ) (hj : j ∈ U) : (f j : ℤ) = c+s*(j:ℤ) :=
    Int.toNat_of_nonneg (pos j hj).le
  have s0 : s ≠ 0 := Int.natAbs_pos.mp (np.trans_le stride)
  have inj : Set.InjOn f U := by
    intro a ha b hb h
    have cast : (f a:ℤ) = (f b:ℤ) := by exact_mod_cast h
    rw [back a ha,back b hb] at cast
    have zero : s*((a:ℤ)-(b:ℤ)) = 0 := by rw [mul_sub,add_left_cancel cast,sub_self]
    have ab : (a:ℤ) = b := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left s0)
    exact_mod_cast ab
  have positive (x : ℕ) (hx : x ∈ A) : 0 < x := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have good : (0:ℤ) < f j := by rw [back j hj]; exact pos j hj
    exact_mod_cast good
  have spacing (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A) (ab : a < b) : a+N ≤ b := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    have neq : (v:ℤ)-(u:ℤ) ≠ 0 := by
      intro z
      have equal : (v:ℤ) = u := sub_eq_zero.mp z
      have nat : v = u := by exact_mod_cast equal
      subst v
      exact (lt_irrefl _ ab)
    have cross : ((f v:ℤ)-(f u:ℤ)) = s*((v:ℤ)-(u:ℤ)) := by
      rw [back v hv,back u hu]
      ring
    have length := congrArg Int.natAbs cross
    rw [Int.natAbs_natCast_sub_natCast_of_ge ab.le,Int.natAbs_mul] at length
    have ge : N ≤ f v-f u := stride.trans (length ▸ Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr neq))
    omega
  rw [show (∑ j ∈ U, 1/sqrt ((f j):ℝ)) = (∑ a ∈ A, 1/sqrt (a:ℝ)) from
    (sum_image (f := fun a : ℕ => (1:ℝ)/sqrt (a:ℝ)) inj).symm]
  exact spaced_inverse_root A np (card_image_le.trans card) positive spacing

/-- Fix the first frequency and both denominators. The two nonzero signs
each contribute an inverse-square-root progression sum of step at least N. -/
theorem determinant_row_inverse_root (U : Finset ℕ) {N K d c : ℕ}
    (np : 0 < N) (stride : N ≤ d) (card : U.card ≤ K) :
    (∑ k ∈ U.filter (fun k => c ≠ d*k), 1/sqrt (((c:ℤ)-(d:ℤ)*(k:ℤ)).natAbs:ℝ)) ≤
      2+4*sqrt ((K:ℝ)/N) := by
  let P := U.filter (fun k => d*k < c)
  let Q := U.filter (fun k => c < d*k)
  have up : (∑ k ∈ P, 1/sqrt (((c:ℤ)-(d:ℤ)*(k:ℤ)).natAbs:ℝ)) ≤ 1+2*sqrt ((K:ℝ)/N) := by
    have good (k : ℕ) (hk : k ∈ P) : 0 < (c:ℤ)+(-(d:ℤ))*(k:ℤ) := by
      have lt : (d:ℤ)*(k:ℤ) < (c:ℤ) := by exact_mod_cast (mem_filter.mp hk).2
      rw [neg_mul,← sub_eq_add_neg]
      omega
    have source := affine_pos_inverse_root P np (s := -(d:ℤ))
      (by simpa using stride) ((card_filter_le U _).trans card : P.card ≤ K) good
    refine le_trans ?_ source
    apply sum_le_sum
    intro k hk
    have same : ((c:ℤ)-(d:ℤ)*(k:ℤ)) = (c:ℤ)+(-(d:ℤ))*(k:ℤ) := by ring
    rw [same]
    have nat := congrArg Int.natAbs (Int.toNat_of_nonneg (good k hk).le)
    rw [← nat,Int.natAbs_natCast]
  have down : (∑ k ∈ Q, 1/sqrt (((c:ℤ)-(d:ℤ)*(k:ℤ)).natAbs:ℝ)) ≤ 1+2*sqrt ((K:ℝ)/N) := by
    have good (k : ℕ) (hk : k ∈ Q) : 0 < (-(c:ℤ))+(d:ℤ)*(k:ℤ) := by
      have lt : (c:ℤ) < (d:ℤ)*(k:ℤ) := by exact_mod_cast (mem_filter.mp hk).2
      omega
    have source := affine_pos_inverse_root Q np (s := (d:ℤ))
      (by simpa using stride) ((card_filter_le U _).trans card : Q.card ≤ K) good
    refine le_trans ?_ source
    apply sum_le_sum
    intro k hk
    have same : ((c:ℤ)-(d:ℤ)*(k:ℤ)) = -((-(c:ℤ))+(d:ℤ)*(k:ℤ)) := by ring
    rw [same,Int.natAbs_neg]
    have nat := congrArg Int.natAbs (Int.toNat_of_nonneg (good k hk).le)
    rw [← nat,Int.natAbs_natCast]
  have split (k : ℕ) :
      (if c ≠ d*k then 1/sqrt (((c:ℤ)-(d:ℤ)*(k:ℤ)).natAbs:ℝ) else 0) =
        (if d*k < c then 1/sqrt (((c:ℤ)-(d:ℤ)*(k:ℤ)).natAbs:ℝ) else 0) +
        (if c < d*k then 1/sqrt (((c:ℤ)-(d:ℤ)*(k:ℤ)).natAbs:ℝ) else 0) := by
    rcases lt_trichotomy (d*k) c with h|h|h
    · simp [h,h.ne.symm,not_lt_of_ge h.le]
    · simp [h]
    · simp [h,h.ne,not_lt_of_ge h.le]
  have partition : (∑ k ∈ U.filter (fun k => c ≠ d*k), 1/sqrt (((c:ℤ)-(d:ℤ)*(k:ℤ)).natAbs:ℝ)) =
      (∑ k ∈ P, 1/sqrt (((c:ℤ)-(d:ℤ)*(k:ℤ)).natAbs:ℝ)) +
      (∑ k ∈ Q, 1/sqrt (((c:ℤ)-(d:ℤ)*(k:ℤ)).natAbs:ℝ)) := by
    rw [show P = U.filter (fun k => d*k < c) from rfl,show Q = U.filter (fun k => c < d*k) from rfl]
    simp_rw [sum_filter,← sum_add_distrib,split]
  rw [partition]
  linarith only [up,down]

/-- Sum over the first frequency. This is the inverse determinant cost
before the outer Cauchy square root. -/
theorem determinant_block_inverse_root (U : Finset ℕ) {N K d₁ d₂ : ℕ}
    (np : 0 < N) (stride : N ≤ d₁) (card : U.card ≤ K) :
    (∑ k₁ ∈ U, ∑ k₂ ∈ U.filter (fun k₂ => k₁*d₂ ≠ k₂*d₁),
      1/sqrt (((k₁:ℤ)*d₂-(k₂:ℤ)*d₁).natAbs:ℝ)) ≤
      2*(K:ℝ)+4*K*sqrt ((K:ℝ)/N) := by
  calc
    _ ≤ ∑ _k ∈ U, (2+4*sqrt ((K:ℝ)/N)) := by
      apply sum_le_sum
      intro k₁ _
      simpa only [Nat.mul_comm d₁,mul_comm (d₁:ℤ),Int.natCast_mul] using
        determinant_row_inverse_root U (c := k₁*d₂) np stride card
    _ = (U.card:ℝ)*(2+4*sqrt ((K:ℝ)/N)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (K:ℝ)*(2+4*sqrt ((K:ℝ)/N)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)
    _ = _ := by ring

#print axioms determinant_block_inverse_root

#print axioms spaced_inverse_root

end OppermannP2.DeterminantSpacing
