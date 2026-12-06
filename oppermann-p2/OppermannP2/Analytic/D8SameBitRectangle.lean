import OppermannP2.Analytic.AdaptivePairD6AggregatePrice

/-! A whole same-bit square can use the same D6 modes as a two-bit pair box. -/

namespace OppermannP2.D8SameBitTriples

open Finset Real LegendreP2 BrunBudget
open AdaptivePairAggregation (binRectangle sum_bins)
open AdaptivePairD6AggregatePrice (prefixPrice prefix_actual)
open AdaptivePairD6Prices (selectedPrice selected_bound height)
open AdaptivePairD6Rectangle (density)
open AdaptiveWindow (moduli signedMass weighted_expansion)
open HalfTable (quarterPrefix)
open LegendreP2.DyadicPrimeMass (Theta4 boundary)
open private AdaptivePairAxis.product_injective product_sign from OppermannP2.Analytic.AdaptivePairAxis

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 300000

private def fullBoxError (n A : ℕ) (P D : Finset ℕ) : ℝ :=
  ∑ q∈P, ∑ r∈P, ∑ d∈D, AdaptiveWindow.sign d * halfTentDivisorDiscrepancy n A (q*r*d)

/-- The unclipped signed square is a lower bound on the ordered cofactor mass. -/
theorem same_bit_main_lower {n A level : ℕ} (P : Finset ℕ) {z e : ℝ}
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : AdaptiveSupport.Brackets (Nat.primesBelow ⌈z⌉₊) rows)
    (relative : BlockSieve.V (Nat.primesBelow ⌈z⌉₊)*(1-e) ≤ AdaptiveSupport.harmonic (rows false level)) :
    (halfRadius n:ℝ)*(∑ q∈P, (q:ℝ)⁻¹)^2*BlockSieve.V (Nat.primesBelow ⌈z⌉₊)*(1-e) -
      |fullBoxError n A P (moduli (rows false level))| ≤
        ∑ q∈P, ∑ r∈P, SieveMass.cofactorMass n A (q*r) z := by
  let S := rows false level
  have prime T (ht : T∈S) p (hp : p∈T) : Nat.Prime p :=
    (Nat.mem_primesBelow.mp ((brackets.supported false level T ht).1 hp)).2
  have cell (q r : ℕ) : signedMass n A (q*r) S =
      (halfRadius n:ℝ)*(q:ℝ)⁻¹*(r:ℝ)⁻¹*AdaptiveSupport.harmonic S +
        ∑ d ∈ moduli S, AdaptiveWindow.sign d * halfTentDivisorDiscrepancy n A (q*r*d) := by
    have h := weighted_expansion n A {q*r} (fun _ => 1) prime
    simp only [sum_singleton,one_mul,halfTentRectangle,one_div,Nat.cast_mul,mul_inv] at h
    convert h using 1
    ring
  have order : (∑ q∈P, ∑ r∈P, signedMass n A (q*r) S) ≤
      ∑ q∈P, ∑ r∈P, SieveMass.cofactorMass n A (q*r) z := by
    apply sum_le_sum
    intro q hq
    apply sum_le_sum
    intro r hr
    have h := AdaptiveWindow.cofactor_bracket n A (q*r) level false brackets
    simp only [AdaptiveBracket.direction,Bool.false_eq_true,ite_false,neg_one_mul] at h
    linarith only [h]
  have total : (∑ q∈P, ∑ r∈P, signedMass n A (q*r) S) =
      (halfRadius n:ℝ)*(∑ q∈P, (q:ℝ)⁻¹)^2*AdaptiveSupport.harmonic S +
      fullBoxError n A P (moduli S) := by
    simp_rw [cell,sum_add_distrib]
    congr 1
    simp only [←sum_mul,←mul_sum]
    ring
  rw [total] at order
  have spread := mul_le_mul_of_nonneg_left relative
    (show 0 ≤ (halfRadius n:ℝ)*(∑ q∈P, (q:ℝ)⁻¹)^2 by positivity)
  exact (by nlinarith only [spread,neg_abs_le (fullBoxError n A P (moduli S))] :
    _ ≤ (halfRadius n:ℝ)*(∑ q∈P, (q:ℝ)⁻¹)^2*AdaptiveSupport.harmonic S +
      fullBoxError n A P (moduli S)).trans order

private theorem regroup {n A : ℕ} {P D : Finset ℕ}
    (prime : ∀ q ∈ P, q.Prime) (dpos : ∀ d ∈ D, 0 < d)
    (ndvd : ∀ q ∈ P, ∀ d ∈ D, ¬q ∣ d) :
    fullBoxError n A P D =
      halfTentRectangle n A P (AdaptivePairAxis.product P D) (fun _ => 1) (fun m => -AdaptiveWindow.sign m) := by
  unfold fullBoxError halfTentRectangle
  apply sum_congr rfl
  intro p _
  rw [AdaptivePairAxis.product,sum_image (AdaptivePairAxis.product_injective prime ndvd),sum_product]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro d hd
  simp only [one_mul]
  change AdaptiveWindow.sign d * halfTentDivisorDiscrepancy n A (p*q*d) =
    -AdaptiveWindow.sign (q*d) * halfTentDivisorDiscrepancy n A (p*(q*d))
  rw [product_sign (prime q hq) (dpos d hd) (ndvd q hq d hd),Nat.mul_assoc]

/-- D6 at the cutoff at the lower endpoint of a complete prime bit. The
large prime is unique in the cofactor times modulus axis, with no ordering
assumption on the two prime indices of the original square. -/
theorem same_bit_spatial (theta : Theta4) {n A a p j B : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (pmin : 47 ≤ p) (big : 15 ≤ B) (level : j ≤ 4*B)
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : AdaptiveSupport.Brackets (quarterPrefix (4*p)) rows)
    {P : Finset ℕ} (box : P ⊆ ((Ico (2^p) (2*2^p)).filter Nat.Prime)) (eta : ℕ → ℝ)
    (counts : ∀ k ∈ Icc 1 15, ((AdaptiveLaneDensity.bin (rows false j) (B-k)).card:ℝ) ≤
      eta k*(2:ℝ)^(B-k:ℕ)) :
    |fullBoxError n A P (moduli (rows false j))|/height n ≤
      (7/2:ℝ)*prefixPrice a p (p+(B-15)) (density p) +
        ∑ k ∈ Icc 1 15, selectedPrice a p (p+(B-k)) (density p*eta k) := by
  have prime q (hq : q∈P) := (mem_filter.mp (box hq)).2
  have inside : P ⊆ Ico (2^p) (2*2^p) := fun p h => (mem_filter.mp (box h)).1
  have positive (d : ℕ) (hd : d ∈ moduli (rows false j)) :=
    (AdaptivePairAxis.smooth_moduli brackets false j hd).1
  have ndvd q (hq : q∈P) d (hd : d∈moduli (rows false j)) : ¬ q∣d := by
    intro dv
    have small := (AdaptivePairAxis.smooth_moduli brackets false j hd).2 q (prime q hq) dv
    have eql : boundary (4*p) = (2:ℝ)^p := by
      unfold boundary
      rw [show ((4*p:ℕ):ℝ)/4 = (p:ℝ) by push_cast; ring,rpow_natCast]
    rw [eql] at small
    exact small.not_ge (by exact_mod_cast (mem_Ico.mp (inside hq)).1)
  have fit (d : ℕ) (hd : d∈moduli (rows false j)) : d.log2 < B :=
    (Nat.log2_lt (positive d hd).ne').mpr (AdaptivePairDensity.dlt brackets false level (by omega) hd)
  have hp : 0 < height n := by
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
    unfold height
    positivity
  rw [regroup prime positive ndvd,sum_bins P P (rows false j) prime ndvd fit]
  let cost := fun b => |binRectangle n A P P (rows false j) p b|/height n
  refine (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hp.le).trans ?_
  rw [sum_div]
  change (∑ b∈range B, cost b) ≤ _
  rw [←sum_range_add_sum_Ico cost (Nat.sub_le B 15), AdaptivePairAggregation.last_fifteen_eq B big]
  apply add_le_add
    (prefix_actual (L:=B-15) theta hn hA score pmin pmin inside inside prime prime positive)
  exact sum_le_sum fun k hk => selected_bound theta hn hA score pmin pmin
    inside inside prime prime positive (counts k hk)

#print axioms same_bit_main_lower
#print axioms same_bit_spatial

end
end OppermannP2.D8SameBitTriples
