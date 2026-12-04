import OppermannP2.Analytic.MobiusChebyshev
import LegendreP2.CompletePrimes

/-! Verify Mertens prefix words by certifying one prime factor at each index. -/

namespace OppermannP2.MobiusChebyshev

open Finset
open scoped ArithmeticFunction.Moebius

def increment (values : ℕ → ℤ) (n : ℕ) : ℤ := values n - values (n-1)

def factorCheck (prime : ℕ → Bool) (values : ℕ → ℤ) (factors : ℕ → ℕ) (n : ℕ) : Bool :=
  let p := factors n
  let q := n/p
  prime p && decide (2 ≤ p ∧ p ≤ n ∧ n%p=0 ∧
    increment values n = if q%p=0 then 0 else -increment values q)

theorem increment_of_factor {prime : ℕ → Bool} {values : ℕ → ℤ} {factors : ℕ → ℕ} {n : ℕ}
    (valid : ∀ p ≤ n, prime p = true → p.Prime)
    (earlier : ∀ j < n, 1 ≤ j → increment values j = μ j)
    (check : factorCheck prime values factors n = true) : increment values n = μ n := by
  unfold factorCheck at check
  let p := factors n
  let q := n/p
  simp only [Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨isPrime, p2, pn, exactDiv, value⟩ := check
  have pp : 0 < p := by omega
  have q1 : 1 ≤ q := (Nat.le_div_iff_mul_le pp).mpr (by simpa using pn)
  have qn : q < n := Nat.div_lt_self (by omega) (by omega)
  have mul : p*q = n := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero exactDiv)
  have mo := moebius_mul_prime (q:=q) (valid p pn isPrime)
  simp only [mul,Nat.dvd_iff_mod_eq_zero, ← earlier q qn q1] at mo
  exact value.trans mo.symm

def checkPrefix (prime : ℕ → Bool) (values : ℕ → ℤ) (factors : ℕ → ℕ)
    (first count : ℕ) : Bool :=
  (List.range' first count).all (factorCheck prime values factors)

theorem checkPrefix_join {prime : ℕ → Bool} {values : ℕ → ℤ} {factors : ℕ → ℕ}
    {first left right : ℕ}
    (front : checkPrefix prime values factors first left = true)
    (back : checkPrefix prime values factors (first+left) right = true) :
    checkPrefix prime values factors first (left+right) = true := by
  unfold checkPrefix at *
  rw [← List.range'_append_1,List.all_append,front,back,Bool.true_and]

theorem mertens_readout {prime : ℕ → Bool} {values : ℕ → ℤ} {factors : ℕ → ℕ} {top : ℕ}
    (valid : ∀ p ≤ top, prime p = true → p.Prime) (zero : values 0 = 0) (one : values 1 = 1)
    (check : checkPrefix prime values factors 2 (top-1) = true) :
    ∀ j ≤ top, values j = mertens j := by
  have inc : ∀ n ≤ top, 1 ≤ n → increment values n = μ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro below positive
      by_cases n1 : n=1
      · subst n
        simp [increment,one,zero]
      · apply increment_of_factor (prime:=prime) (factors:=factors)
          (fun p hp => valid p (hp.trans below))
          (fun j hj hj1 => ih j hj (hj.le.trans below) hj1)
        exact List.all_eq_true.mp check n (List.mem_range'_1.mpr (by omega))
  intro j
  induction j with
  | zero => simpa [mertens] using fun _ : 0 ≤ top => zero
  | succ j ih =>
    intro below
    have next := inc (j+1) below (by omega)
    simp only [increment,Nat.add_sub_cancel] at next
    rw [mertens_succ,← ih (by omega)]
    omega

theorem valid_prime_table {top : ℕ} (fit : top < LegendreP2.CompletePrimes.limit) :
    ∀ p ≤ top, LegendreP2.CompletePrimes.bits.testBit p = true → p.Prime :=
  fun _ within mark => (LegendreP2.CompletePrimes.bits_spec (within.trans_lt fit)).mp mark

#print axioms mertens_readout

end OppermannP2.MobiusChebyshev
