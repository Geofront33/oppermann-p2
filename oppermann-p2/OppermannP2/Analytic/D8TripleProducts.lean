import OppermannP2.Analytic.DistinctProductMass
import OppermannP2.Analytic.PrimeMass
import Mathlib.Data.Nat.Choose.Bounds

/-! Cardinality and reciprocal mass of products of three distinct primes. -/

namespace OppermannP2.D8SameBitTriples

open Finset Real LegendreP2
open LegendreP2.DyadicPrimeMass (Theta4)

open private rough_mul from LegendreP2.BlockSieve

noncomputable section

def tripleProducts (B : Finset ℕ) : Finset ℕ := (B.powersetCard 3).image BlockSieve.divisor

theorem tripleProducts_pos {B : Finset ℕ} (prime : ∀ q∈B,Nat.Prime q)
    {m : ℕ} (hm : m ∈ tripleProducts B) : 0 < m := by
  obtain ⟨S,hS,rfl⟩ := mem_image.mp hm
  exact Finset.prod_pos (fun q h => (prime q ((mem_powersetCard.mp hS).1 h)).pos)

theorem tripleProducts_card {B : Finset ℕ} {p : ℕ} (theta : Theta4) (lo : 40 ≤ p)
    (box : B ⊆ (Ico (2^p) (2*2^p)).filter Nat.Prime) :
    ((tripleProducts B).card:ℝ) ≤ (((1001:ℝ)/(690*p))*(2:ℝ)^p)^3/6 := by
  have bc := (show (B.card:ℝ) ≤ ((Ico (2^p) (2*2^p)).filter Nat.Prime).card by
    exact_mod_cast card_le_card box).trans (dyadic_prime_density theta lo)
  have card : (tripleProducts B).card ≤ B.card.choose 3 := by
    unfold tripleProducts
    exact card_image_le.trans_eq (card_powersetCard ..)
  have power : ((B.card.choose 3:ℕ):ℝ) ≤ (B.card:ℝ)^3/6 := by
    norm_num [Nat.factorial] at *
    convert Nat.choose_le_pow_div (α:=ℝ) 3 B.card using 1 <;> norm_num [Nat.factorial]
  refine (show ((tripleProducts B).card:ℝ) ≤ (B.card.choose 3:ℕ) by exact_mod_cast card).trans (power.trans ?_)
  have bc' : (B.card:ℝ) ≤ ((1001:ℝ)/(690*p))*(2:ℝ)^p := by
    push_cast at bc
    convert bc using 1 <;> ring
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) bc' 3) (by norm_num)

theorem primeProducts_injective {B : Finset ℕ} {k : ℕ} (prime : ∀ q∈B,Nat.Prime q) :
    Set.InjOn BlockSieve.divisor (B.powersetCard k : Set (Finset ℕ)) := by
  intro S hs T ht equal
  have carries {q : ℕ} {U : Finset ℕ} (inside : U ⊆ B) (fact : q.Prime) :
      q ∣ BlockSieve.divisor U → q ∈ U := by
    intro div
    obtain ⟨b,hb,qb⟩ := (fact.prime.dvd_finsetProd_iff id).mp div
    have eq := ((Nat.dvd_prime (prime b (inside hb))).mp qb).resolve_left fact.ne_one
    rwa [eq]
  ext q
  have ss := (mem_powersetCard.mp hs).1
  have tt := (mem_powersetCard.mp ht).1
  constructor
  · intro h
    apply carries tt (prime q (ss h))
    rw [←equal]
    exact dvd_prod_of_mem _ h
  · intro h
    apply carries ss (prime q (tt h))
    rw [equal]
    exact dvd_prod_of_mem _ h

theorem tripleProducts_mass {B : Finset ℕ} (prime : ∀ q∈B,Nat.Prime q) :
    ∑ m∈tripleProducts B, (m:ℝ)⁻¹ ≤ (∑ q∈B, (q:ℝ)⁻¹)^3/6 := by
  unfold tripleProducts
  rw [Finset.sum_image (primeProducts_injective prime)]
  have massBound := DistinctProductMass.mass_le B (f:=fun q => (q:ℝ)⁻¹) (fun q => by positivity) 3
  norm_num [Nat.factorial] at massBound
  simpa only [DistinctProductMass.mass, BlockSieve.divisor, Nat.cast_prod, ←Finset.prod_inv_distrib]
    using massBound

theorem multiplicity_lower (hits : ℕ) :
    (hits.choose 2 : ℤ) - 2*(hits.choose 3 : ℤ) ≤ if 2 ≤ hits then 1 else 0 := by
  by_cases short : hits < 4
  · interval_cases hits <;> decide
  · have pair_le : hits.choose 2 ≤ 2*hits.choose 3 := by
      have step := Nat.choose_succ_right_eq hits 2
      have growth := Nat.mul_le_mul_left (hits.choose 2) (show 2 ≤ hits-2 by omega)
      norm_num at step
      omega
    have cast : (hits.choose 2 : ℤ) ≤ 2*(hits.choose 3 : ℤ) := by exact_mod_cast pair_le
    rw [ite_eq_left (show 2 ≤ hits by omega)]
    omega

theorem product_cutoff_iff {P B : Finset ℕ} (small : ∀ q∈P, Nat.Prime q)
    (large : ∀ q∈B, Nat.Prime q) (separate : Disjoint P B) (m : ℕ) :
    BlockSieve.Survives P (BlockSieve.divisor B) m ↔
      BlockSieve.divisor B ∣ m ∧ BlockSieve.Rough P m := by
  have legal : BlockSieve.Rough P (BlockSieve.divisor B) := by
    intro q hq div
    obtain ⟨b,hb,qb⟩ := ((small q hq).prime.dvd_finsetProd_iff id).mp div
    have eq : q = b := ((Nat.dvd_prime (large b hb)).mp qb).resolve_left (small q hq).ne_one
    exact Finset.disjoint_left.mp separate hq (eq ▸ hb)
  by_cases divides : BlockSieve.divisor B ∣ m
  · obtain ⟨k,rfl⟩ := divides
    have positive : 0 < BlockSieve.divisor B := Finset.prod_pos (fun q h => (large q h).pos)
    simp only [BlockSieve.Survives,Nat.mul_div_cancel_left _ positive,dvd_mul_right,true_and]
    exact (rough_mul legal small).symm
  · simp only [BlockSieve.Survives,divides,false_and]

#print axioms multiplicity_lower
#print axioms product_cutoff_iff
#print axioms tripleProducts_card
#print axioms tripleProducts_mass

end
end OppermannP2.D8SameBitTriples
