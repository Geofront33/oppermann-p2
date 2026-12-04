module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic

@[expose] public section

namespace LegendreP2

/-- Number of squarefree products of exactly `i` primes in `B` that divide `m`. -/
def primeSubsetCount (B : Finset ℕ) (m i : ℕ) : ℕ :=
  ((B.powersetCard i).filter fun T => (∏ p ∈ T, p) ∣ m).card

private theorem primeSetProduct_dvd {T : Finset ℕ} {m : ℕ}
    (hP : ∀ p ∈ T, Nat.Prime p) (hD : ∀ p ∈ T, p ∣ m) : (∏ p ∈ T, p) ∣ m := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hpt ih =>
    have hP' : ∀ q ∈ T, Nat.Prime q := fun q h => hP q (Finset.mem_insert_of_mem h)
    have hD' : ∀ q ∈ T, q ∣ m := fun q h => hD q (Finset.mem_insert_of_mem h)
    have hC : Nat.Coprime p (∏ q ∈ T, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      apply (Nat.coprime_primes (hP p (Finset.mem_insert_self _ _)) (hP' q hq)).mpr
      intro heq
      exact hpt (heq ▸ hq)
    rw [Finset.prod_insert hpt]
    exact hC.mul_dvd_of_dvd_of_dvd (hD p (Finset.mem_insert_self _ _)) (ih hP' hD')

theorem primeSubsetCount_eq_choose (B : Finset ℕ) (m i : ℕ) (hP : ∀ p ∈ B, Nat.Prime p) :
    primeSubsetCount B m i = ((B.filter fun p => p ∣ m).card).choose i := by
  unfold primeSubsetCount
  rw [← Finset.card_powersetCard]
  congr 1
  ext T
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hB, hi⟩, hd⟩
    refine ⟨fun p hp => Finset.mem_filter.mpr ⟨hB hp, ?_⟩, hi⟩
    exact (Finset.dvd_prod_of_mem (fun x : ℕ => x) hp).trans hd
  · rintro ⟨hB, hi⟩
    have hb : T ⊆ B := fun p hp => (Finset.mem_filter.mp (hB hp)).1
    exact ⟨⟨hb, hi⟩, primeSetProduct_dvd (fun p hp => hP p (hb hp))
      (fun _ hp => (Finset.mem_filter.mp (hB hp)).2)⟩

/-- A truncated alternating subset sum leaves a signed error that can pay for
the next term with coefficient `(j+1)/K₀`, if the actual multiplicity is at most `K₀`. -/
theorem bonferroni_omitted_term {K K₀ : ℕ} (j : ℕ) (hK₀ : 0 < K₀) (hK : K ≤ K₀) :
    ((j + 1 : ℕ) : ℝ) / K₀ * K.choose (j+1) ≤
      (-1 : ℝ)^j * ((∑ i ∈ Finset.range (j+1), (-1 : ℝ)^i * K.choose i)
        - (if K = 0 then 1 else 0)) := by
  cases K with
  | zero => simp [Finset.sum_range_succ']
  | succ k =>
    have e : (∑ i ∈ Finset.range (j+1), (-1 : ℝ)^i * (k+1).choose i) =
        (-1 : ℝ)^j * k.choose j := by
      exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := k) (m := j))
    simp only [Nat.succ_ne_zero, if_false, sub_zero, e]
    rw [← mul_assoc, ← mul_pow]
    simp only [neg_mul_neg, one_mul, one_pow]
    have hc : ((k+1 : ℕ) : ℝ) * (k.choose j : ℝ) =
        (((k+1).choose (j+1) : ℕ) : ℝ) * ((j+1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq k j
    rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast hK₀)]
    calc
      _ = ((k+1 : ℕ) : ℝ) * (k.choose j : ℝ) := by rw [hc, mul_comm]
      _ ≤ (k.choose j : ℝ) * K₀ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hK) (by positivity)

/-- Pointwise one-step compensation for the actual divisor indicators of a finite prime block. -/
theorem primeSubsetCount_omitted_term (B : Finset ℕ) (m j K₀ : ℕ) (hP : ∀ p ∈ B, Nat.Prime p)
    (hK₀ : 0 < K₀) (hK : (B.filter fun p => p ∣ m).card ≤ K₀) :
    ((j+1 : ℕ) : ℝ) / K₀ * primeSubsetCount B m (j+1) ≤
      (-1 : ℝ)^j * ((∑ i ∈ Finset.range (j+1), (-1 : ℝ)^i * primeSubsetCount B m i)
        - (if (B.filter fun p => p ∣ m).card = 0 then 1 else 0)) := by
  simp only [primeSubsetCount_eq_choose B m _ hP]
  exact bonferroni_omitted_term j hK₀ hK

/-- The score-dependent bound on the number of actual dividing primes. The two
score hypotheses are in integer-power form and so involve no logarithm rounding. -/
theorem primeBlock_card_score_bound (B : Finset ℕ) (a d h s v : ℕ)
    (ha : 0 < a) (hv : 1 < v) (hP : ∀ p ∈ B, Nat.Prime p)
    (hscore : ∀ p ∈ B, 2 ^ (v-1) ≤ p^4) (hd : 2^(14*s) ≤ d^60)
    (hx : d*a ≤ 2^(h+1)) :
    (B.filter fun p => p ∣ a).card ≤ (60*(h+1)-14*s)/(15*(v-1)) := by
  let T := B.filter fun p => p ∣ a
  have hT : ∀ p ∈ T, p ∈ B ∧ p ∣ a := fun _ hp => Finset.mem_filter.mp hp
  have prod_le : (∏ p ∈ T, p) ≤ a := Nat.le_of_dvd ha
    (primeSetProduct_dvd (fun p hp => hP p (hT p hp).1) (fun p hp => (hT p hp).2))
  have block : 2^((v-1)*T.card) ≤ a^4 := calc
    _ = (2^(v-1))^T.card := pow_mul ..
    _ = (∏ _p ∈ T, 2^(v-1)) := (Finset.prod_const _).symm
    _ ≤ ∏ p ∈ T, p^4 := Finset.prod_le_prod' fun p hp => hscore p (hT p hp).1
    _ = (∏ p ∈ T, p)^4 := Finset.prod_pow _ _ _
    _ ≤ _ := Nat.pow_le_pow_left prod_le _
  have bound : 2^(14*s + ((v-1)*T.card)*15) ≤ 2^((h+1)*60) := calc
    _ = 2^(14*s) * (2^((v-1)*T.card))^15 := by rw [pow_add, pow_mul 2 _ 15]
    _ ≤ d^60 * (a^4)^15 := Nat.mul_le_mul hd (Nat.pow_le_pow_left block _)
    _ = (d*a)^60 := by rw [← pow_mul, mul_pow]
    _ ≤ (2^(h+1))^60 := Nat.pow_le_pow_left hx _
    _ = _ := (pow_mul ..).symm
  have exp_bound : 14*s + ((v-1)*T.card)*15 ≤ (h+1)*60 :=
    (Nat.pow_le_pow_iff_right (by decide : (1:ℕ)<2)).mp bound
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 15*(v-1))).mpr
  change T.card*(15*(v-1)) ≤ 60*(h+1)-14*s
  have score_order : T.card*(15*(v-1)) = ((v-1)*T.card)*15 := by ring
  rw [score_order, Nat.mul_comm 60]
  omega

end LegendreP2
