module

public import LegendreP2.ProofNumeral
public meta import LegendreP2.ProofNumeral
public import LegendreP2.CompletePrimeSieve
public meta import LegendreP2.CompletePrimeSieve

@[expose] public section

set_option compiler.relaxedMetaCheck true

set_option Elab.async false

namespace LegendreP2.CompletePrimes

/-- Construction of the table uses no external data. The native evaluation
supplies a candidate bit string; the equality below checks its whole value. -/
def complement (m width : ℕ) := (m ^^^ (2^width-1)) % 2^width

private theorem complement_spec (m : ℕ) {p width : ℕ} (hp : p < width) :
    (complement m width).testBit p = true ↔ m.testBit p = false := by
  simp only [complement,Nat.testBit_mod_two_pow,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
    hp,decide_true,Bool.true_and,Bool.xor_true,Bool.not_eq_true']

def buildTable := complement (3 ||| group 2 11) limit

/- Each leaf of the exported prime table has at most 256 bits. -/
open Lean Elab Term in
elab "primeTableBits%" : term => pure (ProofNumeral.encode buildTable)

set_option maxRecDepth 100000 in
def bits : ℕ := primeTableBits%

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 17000000 in
/-- The packed table equals the full sieve with every divisor checked. -/
theorem bits_checked : buildTable = bits := by decide +kernel

private theorem table_lookup {b m width p : ℕ} (he : complement m width = b) (hp : p < width)
    {P : Prop} (hm : m.testBit p = false ↔ P) : b.testBit p = true ↔ P := by
  rw [←he,complement_spec m hp]
  exact hm

theorem bits_spec {p : ℕ} (hp : p < limit) : bits.testBit p = true ↔ p.Prime :=
  @table_lookup bits (3 ||| group 2 11) limit p bits_checked hp p.Prime (sieve_complete hp)

def primeSet (top : ℕ) : Finset ℕ := (Finset.range top).filter fun p => bits.testBit p

theorem primeSet_spec {top : ℕ} (ht : top ≤ limit) (p : ℕ) :
    p ∈ primeSet top ↔ p < top ∧ p.Prime := by
  simp only [primeSet,Finset.mem_filter,Finset.mem_range]
  exact and_congr_right fun h => bits_spec (h.trans_le ht)

abbrev smallLimit : ℕ := 3269018

def score (p : ℕ) := (p^4-1).size

def bucket (j : ℕ) := (primeSet smallLimit).filter (fun p => score p = j)

theorem exp15_endpoint : 3269017 < Real.exp 15 ∧ Real.exp 15 < 3269018 := by
  rw [show Real.exp 15 = Real.exp 1^15 by simp]
  constructor
  · calc
      _ < (2.7182818283:ℝ)^15 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _
  · calc
      _ ≤ (2.7182818286:ℝ)^15 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le _
      _ < _ := by norm_num

theorem bucket_spec (p j : ℕ) : p ∈ bucket j ↔ p.Prime ∧ (p:ℝ) < Real.exp 15 ∧ score p = j := by
  simp only [bucket,Finset.mem_filter,primeSet_spec (by decide +kernel : smallLimit ≤ limit)]
  have e := exp15_endpoint
  have cutoff : p < smallLimit ↔ (p:ℝ) < Real.exp 15 := by
    constructor
    · intro h
      exact (show (p:ℝ) ≤ 3269017 by exact_mod_cast (by unfold smallLimit at h; omega : p ≤ 3269017)).trans_lt e.1
    · intro h
      exact_mod_cast h.trans e.2
  rw [cutoff]
  tauto

theorem score_dyadic {p j : ℕ} (hp : 2 ≤ p) (hj : 0 < j) :
    score p = j ↔ 2^(j-1) < p^4 ∧ p^4 ≤ 2^j := by
  have h0 : 0 < p^4 := by positivity
  have hf : score p ≤ j ↔ p^4 ≤ 2^j := by rw [score,Nat.size_le]; omega
  have hg : j-1 < score p ↔ 2^(j-1) < p^4 := by rw [score,Nat.lt_size]; omega
  omega

end LegendreP2.CompletePrimes
