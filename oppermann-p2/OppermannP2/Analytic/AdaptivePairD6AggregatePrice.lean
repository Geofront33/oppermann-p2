import OppermannP2.Analytic.AdaptivePairD6Prices

/-! One real D6 bill for a clipped prime-pair box and its actual
selected lower-sieve polynomial. -/

namespace OppermannP2.AdaptivePairD6AggregatePrice

open Finset Real AdaptivePairD6Prices AdaptivePairAggregation
open AdaptivePairD6Rectangle (density)
open AdaptiveLaneDensity (bin)
open AdaptiveWindow (moduli)
open AdaptiveSupport (Brackets)
open HalfTable (quarterPrefix)
open LegendreP2.DyadicPrimeMass (Theta4)

noncomputable section

/-- The prefix chooses one orientation at its last high product bit. -/
def prefixPrice (a p t : ℕ) (u : ℝ) : ℝ :=
  min (0.867*leftPrice a p t u) (rightPrice a p t u)

/-- The full geometric prefix bill, at the prime density of the
larger prime bin and modulus density one. -/
theorem prefix_actual (theta : Theta4) {n A a p q L : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (pmin : 47 ≤ p) (qmin : 47 ≤ q) {P Q : Finset ℕ}
    (Pbox : P ⊆ Ico (2^p) (2*2^p)) (Qbox : Q ⊆ Ico (2^q) (2*2^q))
    (Pprime : ∀ x ∈ P, x.Prime) (Qprime : ∀ x ∈ Q, x.Prime)
    {support : Finset (Finset ℕ)} (positive : ∀ d ∈ moduli support, 0 < d) :
    (∑ b ∈ range L, |binRectangle n A P Q support q b|/height n) ≤
      (7/2:ℝ)*prefixPrice a p (q+L) (density q) := by
  have rho_nonneg : 0 ≤ density q := by unfold density; positivity
  let cost := fun b => |binRectangle n A P Q support q b|/height n
  have bounds (b : ℕ) : cost b ≤ jointLeftPrice a p (q+b) (density q) ∧
      cost b ≤ jointRightPrice a p (q+b) (density q) := by
    have card : ((bin support b).card:ℝ) ≤ 1*(2:ℝ)^b := by simpa using trivial_bin_count positive b
    obtain ⟨_,hl,hr⟩ := bin_bounds (a := a) theta hn hA score pmin qmin Pbox Qbox Pprime Qprime positive card
    exact ⟨by simpa only [mul_one] using hl, by simpa only [mul_one] using hr⟩
  have lineLeft (b : ℕ) : cost b ≤ (18/25:ℝ)*0.867*
      (leftPrice a p (q+b) (density q) + decay*leftPrice a p (q+b+1) (density q)) := by
    refine (bounds b).1.trans ?_
    unfold jointLeftPrice
    have hs := left_half a p (q+b+1) rho_nonneg
    exact mul_le_mul_of_nonneg_left
      (add_le_add (le_rfl : leftPrice a p (q+b) (density q) ≤ _) hs) (by norm_num)
  have lineRight (b : ℕ) : cost b ≤ (18/25:ℝ)*
      (rightPrice a p (q+b) (density q) + decay*rightPrice a p (q+b+1) (density q)) := by
    refine (bounds b).2.trans ?_
    unfold jointRightPrice
    have hs := right_half a p (q+b+1) rho_nonneg
    exact mul_le_mul_of_nonneg_left
      (add_le_add (le_rfl : rightPrice a p (q+b) (density q) ≤ _) hs) (by norm_num)
  have hl : (∑ b ∈ range L, cost b) ≤ (7/2:ℝ)*(0.867*leftPrice a p (q+L) (density q)) :=
    prefix_bound (charge := cost) (mode := fun t => leftPrice a p t (density q))
      q L (factor := 0.867) (by norm_num) (fun t => leftPrice_nonneg a p t _)
      (fun b _ => left_step a p (q+b) _) (fun b _ => lineLeft b)
  have hr : (∑ b ∈ range L, cost b) ≤ (7/2:ℝ)*rightPrice a p (q+L) (density q) := by
    have raw := prefix_bound (charge := cost) (mode := fun t => rightPrice a p t (density q))
      q L (factor := 1) (by norm_num) (fun t => rightPrice_nonneg a p t rho_nonneg)
      (fun b _ => right_step a p (q+b) rho_nonneg)
      (fun b _ => by simpa only [mul_one] using lineRight b)
    simpa only [one_mul] using raw
  change (∑ b ∈ range L, cost b) ≤ _
  unfold prefixPrice
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 7/2)]
  exact le_min hl hr

private theorem bit_boundary (k : ℕ) : FinePrimeMass.boundary (16*k) = (2:ℝ)^k := by
  rw [FinePrimeMass.boundary,← Real.rpow_natCast]
  congr 1
  push_cast
  ring

private theorem clipped_prime_facts {a b k : ℕ} (lo : 16 < a) (ab : a ≤ b)
    (lower : 16*k ≤ a) (upper : b ≤ 16*(k+1)) :
    FinePrimeMass.block a b ⊆ Ico (2^k) (2*2^k) ∧
      ∀ x ∈ FinePrimeMass.block a b, x.Prime := by
  have loB := FineD9.boundary_mono lower
  have hiB := FineD9.boundary_mono upper
  rw [bit_boundary] at loB hiB
  refine ⟨?_, fun _ h => ((FinePrimeMass.mem_block lo ab).mp h).1⟩
  intro x hx
  obtain ⟨_,l,r⟩ := (FinePrimeMass.mem_block lo ab).mp hx
  refine mem_Ico.mpr ⟨by exact_mod_cast loB.trans l, ?_⟩
  have rr := r.trans_le hiB
  rw [pow_succ, mul_comm ((2:ℝ)^k)] at rr
  exact_mod_cast rr

/-- The normalized absolute discrepancy of the actual pair rectangle.
The density argument comes from a certificate for the selected lower
sieve at each of its fifteen terminal modulus bits. -/
theorem clipped_box_bound (theta : Theta4) {n A a p q j B : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (pmin : 47 ≤ p) (pqlt : p < q) (big : 15 ≤ B) (level : j ≤ 4*B)
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : Brackets (quarterPrefix (AdaptivePairHarmonic.cut p)) rows)
    (eta : ℕ → ℝ)
    (counts : ∀ k ∈ Icc 1 15, ((bin (rows false j) (B-k)).card:ℝ) ≤ eta k*(2:ℝ)^(B-k:ℕ)) :
    |halfTentRectangle n A ((AdaptivePairHarmonic.box p q).image (fun r => (r.1*r.2:ℕ)))
      (moduli (rows false j)) (fun _ => 1) AdaptiveWindow.sign|/height n ≤
      (7/2:ℝ)*prefixPrice a p (q+(B-15)) (density q) +
        ∑ k ∈ Icc 1 15, selectedPrice a p (q+(B-k)) (density q*eta k) := by
  let P := FinePrimeMass.block (4*AdaptivePairHarmonic.lower p) (4*AdaptivePairHarmonic.cut p)
  let Q := FinePrimeMass.block (16*q) (4*AdaptivePairHarmonic.cut q)
  have qmin := pmin.trans pqlt.le
  have pp := clipped_prime_facts (k := p)
    (show 16 < 4*AdaptivePairHarmonic.lower p by unfold AdaptivePairHarmonic.lower; omega)
    (show 4*AdaptivePairHarmonic.lower p ≤ 4*AdaptivePairHarmonic.cut p by
      unfold AdaptivePairHarmonic.lower AdaptivePairHarmonic.cut; omega)
    (show 16*p ≤ 4*AdaptivePairHarmonic.lower p by unfold AdaptivePairHarmonic.lower; omega)
    (show 4*AdaptivePairHarmonic.cut p ≤ 16*(p+1) by unfold AdaptivePairHarmonic.cut; omega)
  have qq := clipped_prime_facts (k := q)
    (show 16 < 16*q by omega)
    (show 16*q ≤ 4*AdaptivePairHarmonic.cut q by unfold AdaptivePairHarmonic.cut; omega)
    le_rfl
    (show 4*AdaptivePairHarmonic.cut q ≤ 16*(q+1) by unfold AdaptivePairHarmonic.cut; omega)
  have positive (d : ℕ) (hd : d ∈ moduli (rows false j)) :=
    (AdaptivePairAxis.smooth_moduli brackets false j hd).1
  have hp : 0 < height n := by
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
    unfold height
    positivity
  rw [on_clipped_box pmin pqlt (by omega : 2 ≤ B) level brackets]
  let cost := fun b => |binRectangle n A P Q (rows false j) q b|/height n
  refine (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hp.le).trans ?_
  change (∑ b ∈ range B, |binRectangle n A P Q (rows false j) q b|)/height n ≤ _
  rw [sum_div]
  change (∑ b ∈ range B, cost b) ≤ _
  rw [← sum_range_add_sum_Ico cost (Nat.sub_le B 15),last_fifteen_eq B big]
  have front := prefix_actual (L := B-15) theta hn hA score pmin qmin
    pp.1 qq.1 pp.2 qq.2 positive
  apply add_le_add front
  apply sum_le_sum
  intro k hk
  exact selected_bound theta hn hA score pmin qmin pp.1 qq.1 pp.2 qq.2 positive (counts k hk)

end

end OppermannP2.AdaptivePairD6AggregatePrice
