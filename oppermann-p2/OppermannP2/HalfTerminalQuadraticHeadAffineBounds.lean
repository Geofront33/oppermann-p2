import Mathlib

/-! An affine majorant of the reciprocal mass kernel lets a block of
affine fees be charged using its first two score moments. -/

namespace OppermannP2.HalfTerminalQuadratic.HeadAffineBounds

open Finset
open scoped BigOperators

set_option Elab.async false

noncomputable def kernel (x : ℝ) : ℝ := 1/x-1/(2*x^2)+1/(3*x^3)

theorem kernel_eq (x : ℝ) (pos : 0 < x) :
    kernel x = (6*x^2-3*x+2)/(6*x^3) := by
  unfold kernel
  field_simp
  ring

/-- The endpoint bounds are directed so that multiplying by a positive fee preserves the inequality. -/
theorem kernel_le_affine {a x b : ℝ} (ap : 0 < a) (lower : a ≤ x) (upper : x ≤ b) :
    kernel x ≤ 1/a-1/(2*b^2)+1/(3*a^3)-(x-a)/(a*b) := by
  have xp := ap.trans_le lower
  have bp := xp.trans_le upper
  have fraction : (x-a)/(a*b) ≤ (x-a)/(a*x) :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr lower) (mul_pos ap xp)
      (mul_le_mul_of_nonneg_left upper ap.le)
  have identity : 1/x = 1/a-(x-a)/(a*x) := by
    field_simp
    ring
  have square : 1/(2*b^2) ≤ 1/(2*x^2) :=
    one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ xp.le upper 2) (by norm_num))
  have cube : 1/(3*x^3) ≤ 1/(3*a^3) :=
    one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ap.le lower 3) (by norm_num))
  unfold kernel
  linarith only [fraction,identity,square,cube]

theorem sum_affine_product (n : ℕ) (A d U V : ℝ) :
    (∑ i ∈ range n, (A+d*(i:ℝ))*(U-V*(i:ℝ))) =
      A*U*n+(d*U-A*V)*((n:ℝ)*((n:ℝ)-1)/2)-
        d*V*((n:ℝ)*((n:ℝ)-1)*(2*(n:ℝ)-1)/6) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Nat.cast_succ]
    ring

theorem block_mass_le (n : ℕ) {a b A d : ℝ} (ap : 0 < a)
    (room : ∀ i ∈ range n, a+(i:ℝ) ≤ b)
    (fees : ∀ i ∈ range n, 0 ≤ A+d*(i:ℝ)) :
    let U : ℝ := 1/a-1/(2*b^2)+1/(3*a^3)
    let V : ℝ := 1/(a*b)
    (∑ i ∈ range n, (A+d*(i:ℝ))*kernel (a+(i:ℝ))) ≤
      A*U*n+(d*U-A*V)*((n:ℝ)*((n:ℝ)-1)/2)-
        d*V*((n:ℝ)*((n:ℝ)-1)*(2*(n:ℝ)-1)/6) := by
  dsimp only
  rw [← sum_affine_product]
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (fees i hi)
  have bound := kernel_le_affine ap (le_add_of_nonneg_right (Nat.cast_nonneg i)) (room i hi)
  simpa only [add_sub_cancel_left,div_eq_mul_inv,one_mul,mul_comm (i:ℝ)] using bound

/-- One upward-rounded anchor and slope bound each fee, including when the slope is negative. -/
theorem ceil_affine_le (base slope : ℝ) (i : ℕ) :
    Int.ceil (base+(i:ℝ)*slope) ≤ Int.ceil base+(i:ℤ)*Int.ceil slope := by
  apply Int.ceil_le.mpr
  push_cast
  exact add_le_add (Int.le_ceil _) (mul_le_mul_of_nonneg_left (Int.le_ceil _) (Nat.cast_nonneg i))

private theorem ceil_add_buffer (x y : ℝ) :
    Int.ceil x+Int.ceil y ≤ Int.ceil (x+y)+1 := by
  have bound : ((Int.ceil x+Int.ceil y:ℤ):ℝ) < ((Int.ceil (x+y)+2:ℤ):ℝ) := by
    push_cast
    linarith only [Int.ceil_lt_add_one x,Int.ceil_lt_add_one y,Int.le_ceil (x+y)]
  have integer : Int.ceil x+Int.ceil y < Int.ceil (x+y)+2 := by exact_mod_cast bound
  omega

/-- Charge integer rounding once for the whole block, with at most one unit for each additional term. -/
theorem sum_ceil_le (n : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range n, Int.ceil (f i)) ≤ Int.ceil (∑ i ∈ range n, f i)+((n-1:ℕ):ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ (fun i => Int.ceil (f i)) (m+1),Finset.sum_range_succ f (m+1)]
      have bound := ceil_add_buffer (∑ i ∈ range (m+1), f i) (f (m+1))
      push_cast [Nat.cast_sub] at ih ⊢
      omega

theorem rounded_block_mass_le (n : ℕ) {a b A d : ℝ} (ap : 0 < a)
    (room : ∀ i ∈ range n, a+(i:ℝ) ≤ b)
    (fees : ∀ i ∈ range n, 0 ≤ A+d*(i:ℝ)) :
    let U : ℝ := 1/a-1/(2*b^2)+1/(3*a^3)
    let V : ℝ := 1/(a*b)
    (∑ i ∈ range n, Int.ceil ((A+d*(i:ℝ))*kernel (a+(i:ℝ)))) ≤
      Int.ceil (A*U*n+(d*U-A*V)*((n:ℝ)*((n:ℝ)-1)/2)-
        d*V*((n:ℝ)*((n:ℝ)-1)*(2*(n:ℝ)-1)/6))+((n-1:ℕ):ℤ) := by
  exact (sum_ceil_le n _).trans (add_le_add_left (Int.ceil_mono (block_mass_le n ap room fees)) _)

#print axioms kernel_le_affine
#print axioms block_mass_le
#print axioms ceil_affine_le
#print axioms rounded_block_mass_le

end OppermannP2.HalfTerminalQuadratic.HeadAffineBounds
