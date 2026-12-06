import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Data.Nat.Size

/-! A nonnegative convolution can be checked by a single radix digit.
The total mass at one bounds every coefficient, so an oversized radix
prevents carries. The executable encoding uses balanced concatenation. -/

namespace OppermannP2.FourierRadixCertificate

open Finset Polynomial

theorem coeff_le_mass (p : ℕ[X]) (i : ℕ) : p.coeff i ≤ p.eval 1 := by
  by_cases inside : i ∈ range (p.natDegree+1)
  · simpa only [eval_eq_sum_range, one_pow, mul_one] using
      (single_le_sum (s:=range (p.natDegree+1)) (f:=p.coeff) (fun _ _ => Nat.zero_le _) inside)
  · rw [coeff_eq_zero_of_natDegree_lt (by simpa using inside)]
    exact Nat.zero_le _

private theorem eval_at_head (p : ℕ[X]) (radix : ℕ) :
    p.eval radix = p.coeff 0 + radix * p.divX.eval radix := by
  conv_lhs => rw [← X_mul_divX_add p]
  simp [Nat.add_comm]

/-- The coefficient bound is uniform, so dividing once removes the
first digit and preserves the hypothesis on the polynomial tail. -/
theorem coeff_eq_digit_of_small (radix : ℕ) (positive : 0 < radix)
    (p : ℕ[X]) (small : ∀ i, p.coeff i < radix) (k : ℕ) :
    p.coeff k = (p.eval radix / radix^k) % radix := by
  induction k generalizing p with
  | zero =>
    rw [pow_zero, Nat.div_one, eval_at_head, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (small 0)]
  | succ k ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    have div_tail : p.eval radix / radix = p.divX.eval radix := by
      rw [eval_at_head, Nat.add_mul_div_left _ _ positive, Nat.div_eq_of_lt (small 0), zero_add]
    rw [div_tail, ← ih p.divX (fun i => by simpa only [coeff_divX] using small (i+1)), coeff_divX]

theorem coeff_eq_digit_of_mass (radix : ℕ) (p : ℕ[X]) (small : p.eval 1 < radix) (k : ℕ) :
    p.coeff k = (p.eval radix / radix^k) % radix :=
  coeff_eq_digit_of_small radix ((Nat.zero_le _).trans_lt small) p
    (fun i => (coeff_le_mass p i).trans_lt small) k

/-- Width `2^height`, stored with the lowest digit first. A generator
can give zero coefficients past its true support. -/
def pack (radix : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, f => f 0
  | height+1, f =>
    let half := 2^height
    pack radix height f + radix^half * pack radix height (fun i => f (half+i))

theorem pack_eq_sum (radix height : ℕ) (f : ℕ → ℕ) :
    pack radix height f = ∑ i ∈ range (2^height), f i * radix^i := by
  induction height generalizing f with
  | zero => simp [pack]
  | succ height ih =>
    rw [pack, ih, ih, pow_succ, Nat.mul_two, sum_range_add, mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [pow_add, Nat.mul_left_comm, ← Nat.mul_assoc]

noncomputable def digitPolynomial (height : ℕ) (f : ℕ → ℕ) : ℕ[X] :=
  ∑ i ∈ range (2^height), monomial i (f i)

@[simp] theorem eval_digitPolynomial (radix height : ℕ) (f : ℕ → ℕ) :
    (digitPolynomial height f).eval radix = pack radix height f := by
  rw [pack_eq_sum, digitPolynomial, eval_finsetSum]
  simp only [eval_monomial]

@[simp] theorem coeff_digitPolynomial (height : ℕ) (f : ℕ → ℕ) (index : ℕ) :
    (digitPolynomial height f).coeff index = if index < 2^height then f index else 0 := by
  classical
  simp only [digitPolynomial, finsetSum_coeff, coeff_monomial, sum_ite_eq', mem_range]

private theorem coeff_monomial_mul_any (p : ℕ[X]) (n k a : ℕ) :
    (monomial n a * p).coeff k = if n ≤ k then a*p.coeff (k-n) else 0 := by
  by_cases h : n ≤ k
  · rw [ite_eq_left h]
    calc
      _ = (monomial n a * p).coeff (k-n+n) := by rw [Nat.sub_add_cancel h]
      _ = _ := coeff_monomial_mul p n (k-n) a
  · rw [ite_eq_right h, coeff_mul]
    apply sum_eq_zero
    intro i hi
    have hi' := Finset.mem_antidiagonal.mp hi
    simp only [coeff_monomial, ite_eq_right (show n ≠ i.1 by omega), zero_mul]

/-- A correction confined to a short translated block needs only the
corresponding coefficients of the other factor, in reverse order. -/
theorem coeff_mul_shifted_block (p : ℕ[X]) (offset length index : ℕ)
    (values : ℕ → ℕ) (fits : offset + length ≤ index + 1) :
    (p * ∑ i ∈ range length, monomial (offset+i) (values i)).coeff index =
      ∑ i ∈ range length, values i * p.coeff (index-offset-i) := by
  rw [mul_comm, sum_mul, finsetSum_coeff]
  refine sum_congr rfl fun i hi => ?_
  have inside := mem_range.mp hi
  rw [coeff_monomial_mul_any, ite_eq_left (show offset+i ≤ index by omega),
    show index-(offset+i) = index-offset-i by omega]

/-- Extract a coefficient from any previously computed radix value. -/
def readDigit (packed bits index : ℕ) : ℕ :=
  (packed >>> (bits*index)) % (2^bits)

theorem readDigit_of_eval (p : ℕ[X]) (bits index : ℕ) (small : p.eval 1 < 2^bits) :
    p.coeff index = readDigit (p.eval (2^bits)) bits index := by
  simpa only [readDigit, Nat.shiftRight_eq_div_pow, pow_mul] using
    coeff_eq_digit_of_mass (2^bits) p small index

theorem convolution_eq_weighted_coefficient (h₁ h₂ : ℕ) (a b : ℕ → ℕ) (w : ℕ[X]) (k : ℕ) :
    ((digitPolynomial h₁ a)^2 * digitPolynomial h₂ b * w).coeff k =
    ∑ i ∈ range (2^h₁), ∑ j ∈ range (2^h₁), ∑ t ∈ range (2^h₂),
      if i+j+t ≤ k then a i*a j*b t*w.coeff (k-(i+j+t)) else 0 := by
  simp only [pow_two, digitPolynomial, sum_mul, mul_sum]
  simp_rw [finsetSum_coeff, monomial_mul_monomial, coeff_monomial_mul_any]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro t _
  rw [Nat.add_comm j i, Nat.mul_comm (a j) (a i)]

/-- Evaluate a triple convolution and a reversed shift-weight vector
with integer multiplication, then inspect only the desired digit. -/
theorem weighted_coefficient (h₁ h₂ h₃ : ℕ) (a b w : ℕ → ℕ) (radix k : ℕ)
    (small : (pack 1 h₁ a)^2 * pack 1 h₂ b * pack 1 h₃ w < radix) :
    ((digitPolynomial h₁ a)^2 * digitPolynomial h₂ b * digitPolynomial h₃ w).coeff k =
      (((pack radix h₁ a)^2 * pack radix h₂ b * pack radix h₃ w) / radix^k) % radix := by
  rw [coeff_eq_digit_of_mass radix _ (by simpa only [eval_mul, eval_pow, eval_digitPolynomial] using small),
    eval_mul, eval_mul, eval_pow, eval_digitPolynomial, eval_digitPolynomial, eval_digitPolynomial]

/-- At a power-of-two radix, concatenate the balanced halves by a
binary shift. Individual coefficient bounds are used only in the proof. -/
def packBits (bits : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, f => f 0
  | height+1, f =>
    let half := 2^height
    packBits bits height f + (packBits bits height (fun i => f (half+i)) <<< (bits*half))

theorem packBits_eq (bits height : ℕ) (f : ℕ → ℕ) :
    packBits bits height f = pack (2^bits) height f := by
  induction height generalizing f with
  | zero => rfl
  | succ height ih =>
    simp only [packBits, pack, ih, Nat.shiftLeft_eq, pow_mul, Nat.mul_comm (pack _ _ _)]

def weightedDigit (h₁ h₂ h₃ : ℕ) (a b w : ℕ → ℕ) (bits k : ℕ) : ℕ :=
  (((packBits bits h₁ a)^2 * packBits bits h₂ b * packBits bits h₃ w) >>> (bits*k)) % (2^bits)

theorem weightedDigit_sound (h₁ h₂ h₃ : ℕ) (a b w : ℕ → ℕ) (bits k : ℕ)
    (small : (pack 1 h₁ a)^2 * pack 1 h₂ b * pack 1 h₃ w < 2^bits) :
    ((digitPolynomial h₁ a)^2 * digitPolynomial h₂ b * digitPolynomial h₃ w).coeff k =
      weightedDigit h₁ h₂ h₃ a b w bits k := by
  simpa only [weightedDigit, packBits_eq, Nat.shiftRight_eq_div_pow, pow_mul] using
    weighted_coefficient h₁ h₂ h₃ a b w (2^bits) k small

#print axioms weighted_coefficient
#print axioms weightedDigit_sound
#print axioms convolution_eq_weighted_coefficient

end OppermannP2.FourierRadixCertificate
