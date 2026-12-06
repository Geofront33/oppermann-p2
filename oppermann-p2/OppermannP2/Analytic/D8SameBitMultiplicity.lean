import OppermannP2.Analytic.D8TripleProducts
import OppermannP2.Analytic.AdaptiveWindow

/-! A same-bit refund counts each supported integer once. -/

namespace OppermannP2.D8SameBitTriples

open Finset Real LegendreP2
open scoped Classical
open private rough_equiv from OppermannP2.Analytic.AdaptiveWindow

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 260000

private def hits (B : Finset ℕ) (m : ℕ) := B.filter (· ∣ m)

private theorem product_dvd_iff {B : Finset ℕ} (prime : ∀ q∈B, Nat.Prime q) (m : ℕ) :
    BlockSieve.divisor B ∣ m ↔ ∀ q∈B, q ∣ m := by
  constructor
  · intro div q h
    exact (Finset.dvd_prod_of_mem _ h).trans div
  · induction B using Finset.induction_on generalizing m with
    | empty => simp [BlockSieve.divisor]
    | @insert q B new ih =>
      intro each
      have qp := prime q (mem_insert_self ..)
      have bp (a : ℕ) (ha : a∈B) := prime a (mem_insert_of_mem ha)
      have separated : q.Coprime (BlockSieve.divisor B) := by
        apply qp.coprime_iff_not_dvd.mpr
        intro div
        obtain ⟨b,hb,qb⟩ := (qp.prime.dvd_finsetProd_iff id).mp div
        have eq := ((Nat.dvd_prime (bp b hb)).mp qb).resolve_left qp.ne_one
        exact new (eq ▸ hb)
      rw [BlockSieve.divisor,prod_insert new]
      exact separated.mul_dvd_of_dvd_of_dvd (each q (mem_insert_self ..))
        (ih bp m (fun a h => each a (mem_insert_of_mem h)))

private theorem counts {B : Finset ℕ} {z : ℝ} (prime : ∀ q∈B, Nat.Prime q)
    (cutoff : ∀ q∈B, z ≤ q) (n A k : ℕ) :
    (∑ d ∈ (B.powersetCard k).image BlockSieve.divisor, SieveMass.cofactorMass n A d z) =
      ∑ m∈SieveMass.halfInterval n A,
        if SieveMass.Rough z m then ((hits B m).card.choose k:ℝ)*halfTent n A m else 0 := by
  rw [sum_image (primeProducts_injective prime)]
  simp only [SieveMass.cofactorMass]
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  have test {S : Finset ℕ} (hS : S ∈ B.powersetCard k) :
      SieveMass.Survives z (BlockSieve.divisor S) m ↔
        SieveMass.Rough z m ∧ S∈(hits B m).powersetCard k := by
    have inside := (mem_powersetCard.mp hS).1
    have size := (mem_powersetCard.mp hS).2
    have large : Disjoint (Nat.primesBelow ⌈z⌉₊) S := by
      apply disjoint_left.mpr
      intro q hq hqS
      exact (Nat.lt_ceil.mp (Nat.mem_primesBelow.mp hq).1).not_ge (cutoff q (inside hqS))
    have small p (hp : p ∈ Nat.primesBelow ⌈z⌉₊) := (Nat.mem_primesBelow.mp hp).2
    have sub_prime q hq := prime q (inside hq)
    have shape := product_cutoff_iff small sub_prime large m
    have has : BlockSieve.divisor S ∣ m ↔ S ∈ (hits B m).powersetCard k := by
      rw [product_dvd_iff sub_prime m,mem_powersetCard]
      simp only [size,true_and,and_true]
      exact ⟨fun h q hq => mem_filter.mpr ⟨inside hq,h q hq⟩,
        fun h q hq => (mem_filter.mp (h hq)).2⟩
    unfold SieveMass.Survives
    rw [←rough_equiv]
    change BlockSieve.Survives (Nat.primesBelow ⌈z⌉₊) (BlockSieve.divisor S) m ↔ _
    rw [shape,rough_equiv,has,and_comm]
  have sub : (hits B m).powersetCard k ⊆ B.powersetCard k := by
    intro S hS
    obtain ⟨inside,size⟩ := mem_powersetCard.mp hS
    exact mem_powersetCard.mpr ⟨inside.trans (filter_subset ..),size⟩
  by_cases rough : SieveMass.Rough z m
  · rw [ite_eq_left rough]
    calc
      _ = ∑ S ∈ B.powersetCard k, if S ∈ (hits B m).powersetCard k then halfTent n A m else 0 := by
        apply sum_congr rfl
        intro S hS
        simp only [test hS,rough,true_and]
      _ = ∑ S ∈ (hits B m).powersetCard k, halfTent n A m := by
        rw [←sum_filter]
        congr 1
        ext S
        simp only [mem_filter]
        exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
      _ = _ := by simp [card_powersetCard,nsmul_eq_mul]
  · rw [ite_eq_right rough]
    apply sum_eq_zero
    intro S hS
    exact ite_eq_right (fun hold => rough ((test hS).mp hold).1)

/-- Refund the weighted mass of points having at least two distinct selected
prime divisors. All selected primes must lie at or above the roughness cutoff. -/
theorem same_bit_multiplicity_lower {B : Finset ℕ} {z : ℝ}
    (prime : ∀ q∈B, Nat.Prime q) (cutoff : ∀ q∈B, z ≤ q) (n A : ℕ) :
    (∑ d ∈ (B.powersetCard 2).image BlockSieve.divisor, SieveMass.cofactorMass n A d z) -
      2*(∑ d∈tripleProducts B, SieveMass.cofactorMass n A d z) ≤
      ∑ m∈SieveMass.halfInterval n A,
        if SieveMass.Rough z m ∧ 2 ≤ (hits B m).card then halfTent n A m else 0 := by
  rw [tripleProducts,counts prime cutoff n A 2,counts prime cutoff n A 3,mul_sum,←sum_sub_distrib]
  apply sum_le_sum
  intro m hm
  by_cases rough : SieveMass.Rough z m
  · simp only [rough,true_and,ite_true]
    let K := (hits B m).card
    have occ := multiplicity_lower K
    have nn : 0 ≤ halfTent n A m := le_max_left _ _
    by_cases many : 2 ≤ K
    · rw [ite_eq_left many] at occ ⊢
      have bound : (K.choose 2:ℝ) - 2*(K.choose 3:ℝ) ≤ 1 := by exact_mod_cast occ
      nlinarith [mul_le_mul_of_nonneg_right bound nn]
    · rw [ite_eq_right many] at occ ⊢
      have bound : (K.choose 2:ℝ) - 2*(K.choose 3:ℝ) ≤ 0 := by exact_mod_cast occ
      nlinarith [mul_le_mul_of_nonneg_right bound nn]
  · simp [rough]

#print axioms same_bit_multiplicity_lower

end
end OppermannP2.D8SameBitTriples
