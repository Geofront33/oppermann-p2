import OppermannP2.Analytic.AdaptiveWindow
import OppermannP2.Analytic.AdaptivePairHarmonic

/-! Regroup the divisor and larger prime of a pair into a single
dyadic axis with a coefficient of absolute value one. -/

namespace OppermannP2.AdaptivePairAxis

open Finset
open HalfTable (quarterPrefix)
open AdaptiveSupport (Brackets)
open AdaptiveWindow (moduli sign)
open LegendreP2.BlockSieve (divisor)
open private orderedPairs_injective from OppermannP2.Analytic.AdaptiveWindow

noncomputable section

def product (B D : Finset ℕ) : Finset ℕ := (B ×ˢ D).image (fun x => x.1*x.2)

theorem smooth_moduli {rows : Bool → ℕ → Finset (Finset ℕ)} {cut : ℕ}
    (brackets : Brackets (quarterPrefix cut) rows) (b : Bool) (j : ℕ)
    {d : ℕ} (hd : d ∈ moduli (rows b j)) :
    0 < d ∧ ∀ q, q.Prime → q ∣ d → (q:ℝ) < LegendreP2.DyadicPrimeMass.boundary cut := by
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hd
  have src := (brackets.supported b j S hs).1
  have prime (q : ℕ) (hq : q ∈ S) : q.Prime := (HalfTable.mem_quarterPrefix.mp (src hq)).1
  have pos : 0 < divisor S := prod_pos (fun q hq => (prime q hq).pos)
  refine ⟨pos, fun q pq dvd => ?_⟩
  have m : q ∈ (divisor S).primeFactors := Nat.mem_primeFactors.mpr ⟨pq, dvd, pos.ne'⟩
  unfold divisor at m
  rw [Nat.primeFactors_prod prime] at m
  exact (HalfTable.mem_quarterPrefix.mp (src m)).2

private theorem product_injective {B D : Finset ℕ}
    (prime : ∀ p ∈ B, p.Prime)
    (coprime : ∀ p ∈ B, ∀ d ∈ D, ¬p ∣ d) :
    Set.InjOn (fun x : ℕ×ℕ => x.1*x.2) (↑(B ×ˢ D) : Set (ℕ×ℕ)) := by
  intro a ha b hb eq
  obtain ⟨ba,_⟩ := mem_product.mp ha
  obtain ⟨bb,db⟩ := mem_product.mp hb
  change a.1*a.2 = b.1*b.2 at eq
  have dvd : a.1 ∣ b.1*b.2 := eq ▸ dvd_mul_right _ _
  have same := (Nat.prime_dvd_prime_iff_eq (prime a.1 ba) (prime b.1 bb)).mp
    (((prime a.1 ba).dvd_mul.mp dvd).resolve_right (coprime a.1 ba b.2 db))
  exact Prod.ext same (Nat.eq_of_mul_eq_mul_left (prime b.1 bb).pos (by simpa [same] using eq))

private theorem product_sign {q d : ℕ} (prime : q.Prime) (dpos : 0 < d) (ndvd : ¬q ∣ d) :
    -sign (q*d) = sign d := by
  have pf : (q*d).primeFactors = insert q d.primeFactors := by
    rw [Nat.primeFactors_mul prime.ne_zero dpos.ne', Nat.Prime.primeFactors prime, singleton_union]
  have absent : q ∉ d.primeFactors := fun h => ndvd (Nat.mem_primeFactors.mp h).2.1
  rw [sign, sign, pf, card_insert_of_notMem absent, pow_succ]
  ring

/-- Associativity and the unique large prime allow a product-discrepancy
rectangle to be written with a fixed smaller-prime axis. -/
theorem regroup {n A : ℕ} {P Q D : Finset ℕ}
    (ordered : ∀ r ∈ P ×ˢ Q, r.1.Prime ∧ r.2.Prime ∧ r.1 < r.2)
    (prime : ∀ q ∈ Q, q.Prime) (dpos : ∀ d ∈ D, 0 < d)
    (ndvd : ∀ q ∈ Q, ∀ d ∈ D, ¬q ∣ d) :
    halfTentRectangle n A ((P ×ˢ Q).image (fun r => (r.1*r.2:ℕ))) D (fun _ => 1) sign =
      halfTentRectangle n A P (product Q D) (fun _ => 1) (fun m => -sign m) := by
  rw [halfTentRectangle, sum_image (orderedPairs_injective ordered), sum_product]
  unfold halfTentRectangle
  apply sum_congr rfl
  intro p _
  rw [product, sum_image (product_injective prime ndvd), sum_product]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro d hd
  change 1 * sign d * halfTentDivisorDiscrepancy n A (p*q*d) =
    1 * (-sign (q*d)) * halfTentDivisorDiscrepancy n A (p*(q*d))
  rw [product_sign (prime q hq) (dpos d hd) (ndvd q hq d hd), mul_assoc p q d]

/-- The regrouped axes of a clipped first-D9 refund box. -/
theorem on_box {n A p q j : ℕ} (lo : 47 ≤ p) (ordered : p < q)
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : Brackets (quarterPrefix (AdaptivePairHarmonic.cut p)) rows) :
    let P := FinePrimeMass.block (4*AdaptivePairHarmonic.lower p) (4*AdaptivePairHarmonic.cut p)
    let Q := FinePrimeMass.block (16*q) (4*AdaptivePairHarmonic.cut q)
    let D := moduli (rows false j)
    halfTentRectangle n A ((AdaptivePairHarmonic.box p q).image (fun r => (r.1*r.2:ℕ)))
      D (fun _ => 1) sign = halfTentRectangle n A P (product Q D) (fun _ => 1) (fun m => -sign m) := by
  intro P Q D
  have facts (x : ℕ) (hx : x ∈ Q) :
      x.Prime ∧ LegendreP2.DyadicPrimeMass.boundary (AdaptivePairHarmonic.cut p) ≤ (x:ℝ) := by
    have a : 16 < 16*q := by omega
    have b : 16*q ≤ 4*AdaptivePairHarmonic.cut q := by unfold AdaptivePairHarmonic.cut; omega
    have good := (FinePrimeMass.mem_block a b).mp hx
    refine ⟨good.1, ?_⟩
    rw [← FineD9.boundary_quarter]
    exact (FineD9.boundary_mono (show 4*AdaptivePairHarmonic.cut p ≤ 16*q by
      unfold AdaptivePairHarmonic.cut; omega)).trans good.2.1
  refine regroup (AdaptivePairHarmonic.ordered lo ordered) (fun x hx => (facts x hx).1)
    (fun d hd => (smooth_moduli brackets false j hd).1) ?_
  intro x hx d hd dvd
  exact ((smooth_moduli brackets false j hd).2 x (facts x hx).1 dvd).not_ge (facts x hx).2


def lowBit (B D : Finset ℕ) (r : ℕ) : Finset ℕ :=
  (product B D).filter (fun x => x < 2^(r+1))

def highBit (B D : Finset ℕ) (r : ℕ) : Finset ℕ :=
  (product B D).filter (fun x => 2^(r+1) ≤ x)

/-- The two normalized densities satisfy a joint occupancy inequality. -/
theorem occupancy (B D : Finset ℕ) (r : ℕ) :
    (lowBit B D r).card + (highBit B D r).card ≤ B.card*D.card := by
  have part : (lowBit B D r).card + (highBit B D r).card = (product B D).card := by
    simpa only [lowBit, highBit, not_lt] using
      Finset.card_filter_add_card_filter_not (s := product B D) (p := fun x => x < 2^(r+1))
  rw [part, ← card_product]
  exact card_image_le

theorem low_box {B D : Finset ℕ} {q s : ℕ}
    (Bbox : B ⊆ Ico (2^q) (2*2^q)) (Dbox : D ⊆ Ico (2^s) (2*2^s)) :
    lowBit B D (q+s) ⊆ Ico (2^(q+s)) (2*2^(q+s)) := by
  intro x hx
  obtain ⟨hprod, hi⟩ := mem_filter.mp hx
  obtain ⟨⟨u,v⟩, hpair, rfl⟩ := mem_image.mp hprod
  obtain ⟨bu,dv⟩ := mem_product.mp hpair
  refine mem_Ico.mpr ⟨?_, ?_⟩
  · rw [pow_add]
    exact Nat.mul_le_mul (mem_Ico.mp (Bbox bu)).1 (mem_Ico.mp (Dbox dv)).1
  · simpa only [pow_succ, Nat.mul_comm 2] using hi

theorem high_box {B D : Finset ℕ} {q s : ℕ}
    (Bbox : B ⊆ Ico (2^q) (2*2^q)) (Dbox : D ⊆ Ico (2^s) (2*2^s)) :
    highBit B D (q+s) ⊆ Ico (2^(q+s+1)) (2*2^(q+s+1)) := by
  intro x hx
  obtain ⟨hprod, lo⟩ := mem_filter.mp hx
  obtain ⟨⟨u,v⟩, hpair, rfl⟩ := mem_image.mp hprod
  obtain ⟨bu,dv⟩ := mem_product.mp hpair
  refine mem_Ico.mpr ⟨lo, ?_⟩
  calc
    _ < (2*2^q)*(2*2^s) := Nat.mul_lt_mul_of_lt_of_lt (mem_Ico.mp (Bbox bu)).2
      (mem_Ico.mp (Dbox dv)).2
    _ = _ := by rw [pow_succ, pow_add]; ring

/-- Under the two dyadic density bounds, high-bit occupancy costs twice
as much as low-bit occupancy. -/
theorem weighted_occupancy (B D : Finset ℕ) (q s : ℕ) {rho tau : ℝ}
    (rho_nonneg : 0 ≤ rho)
    (rho_count : (B.card:ℝ) ≤ rho*(2:ℝ)^q) (tau_count : (D.card:ℝ) ≤ tau*(2:ℝ)^s) :
    ((lowBit B D (q+s)).card:ℝ)/(2:ℝ)^(q+s) +
      2*((highBit B D (q+s)).card:ℝ)/(2:ℝ)^(q+s+1) ≤ rho*tau := by
  have scale : 0 < (2:ℝ)^(q+s) := by positivity
  have e (u v : ℕ) :
      ((u:ℝ)/(2:ℝ)^(q+s)) + 2*(v:ℝ)/(2:ℝ)^(q+s+1) =
        ((u:ℝ)+v)/(2:ℝ)^(q+s) := by
    rw [pow_succ]
    field_simp [scale.ne']
  rw [e]
  apply (div_le_iff₀ scale).mpr
  calc
    _ ≤ (B.card:ℝ) * (D.card:ℝ) := by exact_mod_cast occupancy B D (q+s)
    _ ≤ (rho*(2:ℝ)^q)*(tau*(2:ℝ)^s) :=
      mul_le_mul rho_count tau_count (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [pow_add]; ring

end

end OppermannP2.AdaptivePairAxis
