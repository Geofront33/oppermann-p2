import OppermannP2.Analytic.MobiusMertensPilot

/-! Packed proposal for the Mertens values through `2^18`. -/

namespace OppermannP2.MobiusChebyshev.Base18

open LegendreP2.CompletePrimes (bits bits_spec limit)

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private def primeBits : ℕ := mertensPrimeBits% 262145
def prime (p : ℕ) : Bool := primeBits.testBit p
private def factors : Words := mertensFactors% 262144
def factor (n : ℕ) : ℕ := let p := factors.read n; if p=0 then n else p
private def bank : Words := mertensValues% 262144
def values (n : ℕ) : ℤ := (bank.read n : ℤ)-32768

private theorem prime_checked : bits % 2^262145 = primeBits := by decide +kernel

theorem prime_valid : ∀ p ≤ 262144, prime p = true → p.Prime := by
  intro p within accepted
  unfold prime at accepted
  simp only [← prime_checked, Nat.testBit_mod_two_pow, show p<262145 by omega,
    decide_true, Bool.true_and] at accepted
  exact (bits_spec (within.trans_lt (by decide : 262144 < limit))).mp accepted

theorem values_zero : values 0 = 0 := by decide
theorem values_one : values 1 = 1 := by decide

#print axioms prime_valid

end OppermannP2.MobiusChebyshev.Base18
