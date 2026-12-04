module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Range
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic

@[expose] public section

set_option Elab.async false

namespace LegendreP2.CompletePrimes

/-- Bit i is set at the positions 0,d,...,(2^k-1)d. -/
def stripe (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let lo := stripe d k
    lo ||| (lo <<< (2^k*d))

theorem stripe_spec {d : ℕ} (hd : 0 < d) (k n : ℕ) :
    (stripe d k).testBit n = true ↔ d ∣ n ∧ n < 2^k*d := by
  induction k generalizing n with
  | zero =>
    simp only [stripe,Nat.testBit_one_eq_true_iff_self_eq_zero,pow_zero,one_mul]
    constructor
    · rintro rfl; exact ⟨dvd_zero _,hd⟩
    · rintro ⟨h,h'⟩
      by_contra! hpos
      exact (Nat.le_of_dvd (by omega) h).not_gt h'
  | succ k ih =>
    simp only [stripe,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,ih,pow_succ,Nat.mul_two,Nat.add_mul]
    by_cases h : 2^k*d ≤ n
    · rw [Nat.dvd_sub_iff_left h (dvd_mul_left d (2^k))]
      omega
    · omega

def limit : ℕ := 2^22

def multiples (d : ℕ) := stripe d ((limit/d).log2+1) <<< (2*d)

theorem multiples_spec {d n : ℕ} (hd : 0 < d) (hn : n < limit) :
    (multiples d).testBit n = true ↔ 2*d ≤ n ∧ d ∣ n := by
  have bound : limit < 2^((limit/d).log2+1)*d :=
    (Nat.div_lt_iff_lt_mul hd).mp Nat.lt_log2_self
  simp only [multiples,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,stripe_spec hd]
  by_cases h : 2*d ≤ n
  · rw [Nat.dvd_sub_iff_left h (dvd_mul_left d 2)]
    omega
  · omega

def hasNoDivisor (n : ℕ) : ℕ → Bool
  | 0 => true
  | q+1 => hasNoDivisor n q && decide (q+1 < 2 ∨ n%(q+1) ≠ 0)

theorem hasNoDivisor_spec (n k : ℕ) : hasNoDivisor n k = true ↔ ∀ d, 2 ≤ d → d ≤ k → ¬ d ∣ n := by
  induction k with
  | zero => simp [hasNoDivisor]; omega
  | succ k ih =>
    rw [hasNoDivisor,Bool.and_eq_true,ih,decide_eq_true_eq]
    constructor
    · rintro ⟨h,hh⟩ d h₂ hle
      by_cases hdk : d≤k
      · exact h d h₂ hdk
      · have hd : d=k+1 := by omega
        subst d
        exact fun hf => hh.resolve_left (by omega) (Nat.mod_eq_zero_of_dvd hf)
    · intro h
      exact ⟨fun d lo hi => h d lo (by omega),by
        by_cases lo : 2 ≤ k+1
        · exact .inr (fun eqn => h (k+1) lo le_rfl (Nat.dvd_of_mod_eq_zero eqn))
        · exact .inl (by omega)⟩

def smallPrime (n : ℕ) := decide (2 ≤ n) && hasNoDivisor n n.sqrt

theorem smallPrime_spec (p : ℕ) : smallPrime p = true ↔ p.Prime := by
  rw [smallPrime,Bool.and_eq_true,decide_eq_true_eq,hasNoDivisor_spec]
  exact Nat.prime_def_le_sqrt.symm

/-- All marked multiples of prime divisors in [a,a+2^k). -/
def group (a : ℕ) : ℕ → ℕ
  | 0 => if smallPrime a then multiples a else 0
  | k+1 => group a k ||| group (a+2^k) k

theorem group_spec (k a n : ℕ) (hn : n < limit) :
    (group a k).testBit n = true ↔ ∃ d, a ≤ d ∧ d < a+2^k ∧ d.Prime ∧ 2*d ≤ n ∧ d ∣ n := by
  induction k generalizing a with
  | zero =>
    simp only [group,pow_zero,smallPrime_spec]
    split_ifs with hp
    · rw [multiples_spec hp.pos hn]
      constructor
      · intro h; exact ⟨a,le_rfl,by omega,hp,h⟩
      · rintro ⟨d,h₁,h₂,_,h⟩; simpa [show d=a by omega] using h
    · simp only [Nat.zero_testBit,Bool.false_eq_true,false_iff]
      rintro ⟨d,h₁,h₂,hP,_⟩; exact hp (by simpa [show d=a by omega] using hP)
  | succ k ih =>
    rw [group,Nat.testBit_or,Bool.or_eq_true,ih,ih,pow_succ,Nat.mul_two]
    constructor
    · rintro (⟨d,lo,hi,h⟩|⟨d,lo,hi,h⟩) <;> exact ⟨d,by omega,by omega,h⟩
    · rintro ⟨d,lo,hi,h⟩
      by_cases hl : d < a+2^k
      · exact .inl ⟨d,lo,hl,h⟩
      · exact .inr ⟨d,by omega,by omega,h⟩

private theorem arithmetic_classifies {n : ℕ} (hn : n < limit) :
    ¬ (n < 2 ∨ ∃ d, 2 ≤ d ∧ d < 2+2^11 ∧ d.Prime ∧ 2*d ≤ n ∧ d ∣ n) ↔ n.Prime := by
  constructor
  · intro h
    by_contra hnot
    apply h
    by_cases hs : n < 2
    · exact .inl hs
    have hfac := Nat.minFac_prime (by omega : n ≠ 1)
    have hdiv := Nat.minFac_dvd n
    have hsq : n.minFac*n.minFac ≤ n := by
      simpa [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < n) hnot
    have hlim : n.minFac ≤ n.sqrt := Nat.le_sqrt.mpr hsq
    have hnroot : n.sqrt ≤ 2048 :=
      Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (hn.trans_le (by decide +kernel : limit ≤ (2048+1)^2)))
    have h₂ : 2*n.minFac ≤ n := by
      have hsq := Nat.le_sqrt.mp hlim
      exact (Nat.mul_le_mul_right n.minFac hfac.two_le).trans hsq
    exact .inr ⟨n.minFac,hfac.two_le,by norm_num; omega,hfac,h₂,hdiv⟩
  · rintro hp (h|⟨q,_,_,hQ,hh,hd⟩)
    · exact hp.two_le.not_gt h
    · obtain hn1 | heq := (Nat.dvd_prime hp).mp hd
      · exact hQ.ne_one hn1
      · have := hQ.two_le; omega

private theorem combine_false {x a b : Bool} {P Q R : Prop} [Decidable P]
    (hx : x = (a || b)) (ha : a = decide P) (hb : b = true ↔ Q) (hr : ¬(P ∨ Q) ↔ R) :
    x = false ↔ R := by
  rw [hx,ha,Bool.eq_false_iff]
  change ¬((decide P || b) = true) ↔ R
  simp only [Bool.or_eq_true, decide_eq_true_eq,hb]
  exact hr

private theorem masking (m n : ℕ) {Q R : Prop} (hm : m.testBit n = true ↔ Q)
    (hr : ¬ (n<2 ∨ Q) ↔ R) : (3 ||| m).testBit n = false ↔ R :=
  @combine_false ((3 ||| m).testBit n) ((3:ℕ).testBit n) (m.testBit n)
    (n < 2) Q R _ (Nat.testBit_or 3 m n) (Nat.testBit_two_pow_sub_one 2 n) hm hr

theorem sieve_complete {n : ℕ} (hn : n < limit) :
    (3 ||| group 2 11).testBit n = false ↔ n.Prime :=
  masking (group 2 11) n (group_spec 11 2 n hn) (arithmetic_classifies hn)

end LegendreP2.CompletePrimes
