import LegendreP2.CompletePrimes
import Mathlib.Algebra.Order.Floor.Div

namespace OppermannP2.InitialCertificate.SegmentPrimes

open LegendreP2.CompletePrimes

/-- Distance from the origin to the first multiple of `d`. -/
def shift (origin d : ℕ) := (origin ⌈/⌉ d) * d - origin

theorem shift_spec {origin d i : ℕ} (hd : 0 < d) :
    d ∣ origin + i ↔ shift origin d ≤ i ∧ d ∣ i - shift origin d := by
  let first := (origin ⌈/⌉ d) * d
  have hceil : origin ≤ first := by
    simpa only [first, Nat.mul_comm] using
      (ceilDiv_le_iff_le_mul hd).mp (le_refl (origin ⌈/⌉ d))
  have equ : origin + shift origin d = first := by unfold shift; omega
  have div : d ∣ origin + shift origin d := by rw [equ]; exact dvd_mul_left d _
  have small : shift origin d < d := by
    change first - origin < d
    have upper : first ≤ origin + d - 1 := Nat.div_mul_le_self _ _
    omega
  constructor
  · intro divides
    have hle : shift origin d ≤ i := by
      by_contra! h
      have opp := Nat.dvd_sub div divides
      rw [show origin + shift origin d - (origin + i) = shift origin d - i by omega] at opp
      have bad := Nat.le_of_dvd (by omega : 0 < shift origin d - i) opp
      omega
    have dv := Nat.dvd_sub divides div
    exact ⟨hle, by simpa only [show origin + i - (origin + shift origin d) = i - shift origin d by omega] using dv⟩
  · rintro ⟨hle, dv⟩
    exact (show origin + shift origin d + (i - shift origin d) = origin + i by omega) ▸ Nat.dvd_add div dv

def stripeAt (origin d : ℕ) := stripe d ((limit / d).log2 + 1) <<< shift origin d

theorem stripeAt_spec {origin d i : ℕ} (hd : 0 < d) (hi : i < limit) :
    (stripeAt origin d).testBit i = true ↔ d ∣ origin + i := by
  have bound : limit < 2 ^ ((limit / d).log2 + 1) * d :=
    (Nat.div_lt_iff_lt_mul hd).mp Nat.lt_log2_self
  simp only [stripeAt, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, stripe_spec hd]
  rw [shift_spec hd]
  have limits : i - shift origin d < 2 ^ ((limit / d).log2 + 1) * d := by omega
  tauto

def segment (origin d : ℕ) : ℕ → ℕ
  | 0 => if smallPrime d then stripeAt origin d else 0
  | k + 1 => segment origin d k ||| segment origin (d + 2 ^ k) k

theorem segment_spec (origin d k : ℕ) {i : ℕ} (hi : i < limit) :
    (segment origin d k).testBit i = true ↔
      ∃ p, d ≤ p ∧ p < d + 2 ^ k ∧ p.Prime ∧ p ∣ origin + i := by
  induction k generalizing d with
  | zero =>
    simp only [segment, pow_zero, smallPrime_spec]
    split_ifs with hp
    · rw [stripeAt_spec hp.pos hi]
      constructor
      · exact fun div => ⟨d, le_rfl, by omega, hp, div⟩
      · rintro ⟨p, hlo, hhi, _, div⟩
        simpa only [show p = d by omega] using div
    · simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]
      rintro ⟨p, hlo, hhi, pr, _⟩
      exact hp (by simpa only [show p = d by omega] using pr)
  | succ k ih =>
    rw [segment, Nat.testBit_or, Bool.or_eq_true, ih, ih, pow_succ, Nat.mul_two]
    constructor
    · rintro (⟨p, hlo, hhi, pr, div⟩ | ⟨p, hlo, hhi, pr, div⟩) <;>
        exact ⟨p, by omega, by omega, pr, div⟩
    · rintro ⟨p, hlo, hhi, pr, div⟩
      by_cases h : p < d + 2 ^ k
      · exact .inl ⟨p, hlo, h, pr, div⟩
      · exact .inr ⟨p, by omega, by omega, pr, div⟩

def upperSieve : ℕ := complement (segment limit 2 12) limit

theorem upperSieve_prime {i : ℕ} (hi : i < limit) :
    upperSieve.testBit i = true ↔ (limit + i).Prime := by
  have hpositive : 2 ≤ limit + i := by unfold limit; omega
  have bound : limit + i < 4096 ^ 2 := by unfold limit at hi ⊢; omega
  have hr : (limit + i).sqrt < 4096 := Nat.sqrt_lt'.mpr bound
  have comp : ¬((segment limit 2 12).testBit i = true) ↔ (limit + i).Prime := by
    rw [segment_spec _ _ _ hi]
    constructor
    · intro h
      refine Nat.prime_def_le_sqrt.mpr ⟨hpositive, ?_⟩
      intro d hd hlo hdiv
      have pr : d.minFac.Prime := Nat.minFac_prime (by omega)
      have dp : d.minFac ≤ d := Nat.minFac_le (by omega)
      exact h ⟨d.minFac, pr.two_le, dp.trans_lt (hlo.trans_lt (hr.trans (by decide))), pr,
        (Nat.minFac_dvd d).trans hdiv⟩
    · rintro h ⟨p, hp, hq, pr, div⟩
      obtain eq | eq := (Nat.dvd_prime h).mp div
      · exact pr.ne_one eq
      · unfold limit at eq
        omega
  unfold upperSieve complement
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
    hi, decide_true, Bool.true_and, Bool.xor_true, Bool.not_eq_true']
  simpa only [Bool.eq_false_iff] using comp

end OppermannP2.InitialCertificate.SegmentPrimes
