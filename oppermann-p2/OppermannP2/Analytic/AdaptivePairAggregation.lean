import OppermannP2.Analytic.AdaptivePairDensity
import OppermannP2.Analytic.AdaptivePairOccupancy
import OppermannP2.Analytic.PairOccupancy

/-! Exact product-axis rectangle partition and geometric pricing of
the low modulus bins. -/

namespace OppermannP2.AdaptivePairAggregation

open Finset Real
open AdaptiveLaneDensity (bin)
open AdaptivePairAxis (lowBit highBit product)
open AdaptiveWindow (moduli)
open AdaptiveSupport (Brackets)
open HalfTable (quarterPrefix)
open LegendreP2.DyadicPrimeMass (Theta4 boundary)
open private AdaptivePairAxis.product_injective from OppermannP2.Analytic.AdaptivePairAxis

noncomputable section

/-- Restrict the modulus bit and the induced product bit simultaneously.
Both induced product bits retain the same sieve sign. -/
def binRectangle (n A : ℕ) (P Q : Finset ℕ) (support : Finset (Finset ℕ))
    (q r : ℕ) : ℝ :=
  halfTentRectangle n A P (lowBit Q (bin support r) (q+r)) (fun _ => 1) (fun k => -AdaptiveWindow.sign k) +
  halfTentRectangle n A P (highBit Q (bin support r) (q+r)) (fun _ => 1) (fun k => -AdaptiveWindow.sign k)

/-- Exact split of a signed rectangle at the product-bit boundary. -/
theorem split_product (n A : ℕ) (P Q D : Finset ℕ) (i : ℕ) (w c : ℕ → ℝ) :
    halfTentRectangle n A P (product Q D) w c =
      halfTentRectangle n A P (lowBit Q D i) w c +
      halfTentRectangle n A P (highBit Q D i) w c := by
  classical
  simp only [halfTentRectangle,lowBit,highBit,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro k _
  by_cases h : k < 2^(i+1)
  · simp [h,not_le_of_gt h]
  · simp [h,le_of_not_gt h]

private theorem sum_product_moduli {Q D : Finset ℕ} (pr : ∀ p ∈ Q, p.Prime)
    (ndvd : ∀ p ∈ Q, ∀ d ∈ D, ¬p ∣ d) (f : ℕ → ℝ) :
    (∑ k ∈ product Q D, f k) = ∑ d ∈ D, ∑ p ∈ Q, f (p*d) := by
  rw [product,sum_image (AdaptivePairAxis.product_injective pr ndvd),sum_product_right]

/-- The actual finite set of sieve supports partitions into binary
modulus bins, and each induced product axis splits into its two bits. -/
theorem sum_bins {n A q B : ℕ} (P Q : Finset ℕ) (support : Finset (Finset ℕ))
    (prime : ∀ p ∈ Q, p.Prime)
    (ndvd : ∀ p ∈ Q, ∀ d ∈ moduli support, ¬p ∣ d)
    (fits : ∀ d ∈ moduli support, d.log2 < B) :
    halfTentRectangle n A P (product Q (moduli support)) (fun _ => 1) (fun k => -AdaptiveWindow.sign k) =
      ∑ r ∈ range B, binRectangle n A P Q support q r := by
  classical
  let M := moduli support
  rw [show (∑ r ∈ range B, binRectangle n A P Q support q r) =
      ∑ r ∈ range B, halfTentRectangle n A P (product Q (bin support r))
        (fun _ => 1) (fun k => -AdaptiveWindow.sign k) from
    sum_congr rfl (fun r _ => (split_product n A P Q (bin support r) (q+r) _ _).symm)]
  unfold halfTentRectangle
  rw [Finset.sum_comm (s := range B) (t := P)]
  apply sum_congr rfl
  intro p _
  let f := fun k => (1:ℝ) * (-AdaptiveWindow.sign k) * halfTentDivisorDiscrepancy n A (p*k)
  change (∑ k ∈ product Q M, f k) = ∑ r ∈ range B, ∑ k ∈ product Q (bin support r), f k
  rw [sum_product_moduli prime ndvd]
  have small (r p : ℕ) (hp : p ∈ Q) (d : ℕ) (hd : d ∈ bin support r) : ¬p ∣ d :=
    ndvd p hp d (mem_filter.mp hd).1
  simp_rw [sum_product_moduli prime (small _)]
  exact (sum_fiberwise_of_maps_to (fun d hd => mem_range.mpr (fits d hd))
    (fun d => ∑ p ∈ Q, f (p*d))).symm

/-- The lower-sieve divisor support has no missing end bin, and all
the rectangles come from the exact clipped prime-pair discrepancy. -/
theorem on_clipped_box {n A p q j B : ℕ} (pmin : 47 ≤ p) (pqlt : p < q)
    (big : 2 ≤ B) (level : j ≤ 4*B)
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : Brackets (quarterPrefix (AdaptivePairHarmonic.cut p)) rows) :
    let P := FinePrimeMass.block (4*AdaptivePairHarmonic.lower p) (4*AdaptivePairHarmonic.cut p)
    let Q := FinePrimeMass.block (16*q) (4*AdaptivePairHarmonic.cut q)
    halfTentRectangle n A ((AdaptivePairHarmonic.box p q).image (fun r => (r.1*r.2:ℕ)))
      (moduli (rows false j)) (fun _ => 1) AdaptiveWindow.sign =
      ∑ r ∈ range B, binRectangle n A P Q (rows false j) q r := by
  dsimp only
  rw [AdaptivePairAxis.on_box pmin pqlt brackets]
  let Q := FinePrimeMass.block (16*q) (4*AdaptivePairHarmonic.cut q)
  have facts (x : ℕ) (hx : x ∈ Q) : x.Prime ∧
      boundary (AdaptivePairHarmonic.cut p) ≤ (x:ℝ) := by
    have a : 16 < 16*q := by omega
    have b : 16*q ≤ 4*AdaptivePairHarmonic.cut q := by unfold AdaptivePairHarmonic.cut; omega
    have good := (FinePrimeMass.mem_block a b).mp hx
    refine ⟨good.1, ?_⟩
    rw [← FineD9.boundary_quarter]
    exact (FineD9.boundary_mono (show 4*AdaptivePairHarmonic.cut p ≤ 16*q by
      unfold AdaptivePairHarmonic.cut; omega)).trans good.2.1
  apply sum_bins _ _ _ (fun x hx => (facts x hx).1)
  · intro x hx d hd dvd
    exact ((AdaptivePairAxis.smooth_moduli brackets false j hd).2 x
      (facts x hx).1 dvd).not_ge (facts x hx).2
  · intro d hd
    exact (Nat.log2_lt (AdaptivePairAxis.smooth_moduli brackets false j hd).1.ne').mpr
      (AdaptivePairDensity.dlt brackets false level big hd)

/-- Actual low and high product bits of a supported sieve modulus. -/
theorem bin_boxes {q r : ℕ} {Q : Finset ℕ} {support : Finset (Finset ℕ)}
    (Qbox : Q ⊆ Ico (2^q) (2*2^q))
    (positive : ∀ d ∈ moduli support, 0 < d) :
    lowBit Q (bin support r) (q+r) ⊆ Ico (2^(q+r)) (2*2^(q+r)) ∧
    highBit Q (bin support r) (q+r) ⊆ Ico (2^(q+r+1)) (2*2^(q+r+1)) :=
  ⟨AdaptivePairAxis.low_box Qbox (AdaptivePairDensity.box positive r),
    AdaptivePairAxis.high_box Qbox (AdaptivePairDensity.box positive r)⟩

def decay : ℝ := (√(2:ℝ))⁻¹

theorem decay_nonneg : 0 ≤ decay := by unfold decay; positivity

theorem decay_lt_one : decay < 1 := inv_lt_one_of_one_lt₀ one_lt_sqrt_two

private theorem sum_steps {mode : ℕ → ℝ} (q L : ℕ)
    (nonneg : ∀ t, 0 ≤ mode t)
    (step : ∀ b < L, mode (q+b) ≤ decay*mode (q+b+1)) :
    (∑ b ∈ range L, mode (q+b+1)) ≤ mode (q+L)/(1-decay) := by
  have dp : 0 < 1-decay := sub_pos.mpr decay_lt_one
  induction L with
  | zero => simp [div_nonneg (nonneg _) dp.le]
  | succ L ih =>
    rw [sum_range_succ]
    have hs := step L (Nat.lt_succ_self _)
    have hprev := ih (fun b hb => step b (hb.trans (Nat.lt_succ_self _)))
    have hmid := add_le_add_left (hprev.trans (div_le_div_of_nonneg_right hs dp.le))
      (mode (q+L+1))
    refine hmid.trans_eq ?_
    rw [show q+(L+1) = q+L+1 by omega]
    field_simp [dp.ne']
    ring

/-- Common-direction charges for the full prefix, anchored at its
last high product bit. Each lower bit and each half-density high bit
has one geometric factor. The chosen orientation's location factor
is a fixed scalar and stays outside the sum. -/
theorem prefix_bound (q L : ℕ) {charge mode : ℕ → ℝ} {factor : ℝ}
    (fac : 0 ≤ factor) (nonneg : ∀ t, 0 ≤ mode t)
    (step : ∀ b < L, mode (q+b) ≤ decay*mode (q+b+1))
    (local_bound : ∀ b < L, charge b ≤
      (18/25:ℝ)*factor*(mode (q+b) + decay*mode (q+b+1))) :
    (∑ b ∈ range L, charge b) ≤ (7/2:ℝ)*(factor*mode (q+L)) := by
  have lead : 0 ≤ (18/25:ℝ)*factor := by positivity
  have lo : ∀ b ∈ range L, charge b ≤ ((18/25:ℝ)*factor*(2*decay))*mode (q+b+1) := by
    intro b hb
    have lt := mem_range.mp hb
    refine (local_bound b lt).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add_left (step b lt) _) lead).trans_eq ?_
    ring
  have hd : 2*decay = √(2:ℝ) := by
    unfold decay
    field_simp [(sqrt_pos.mpr (show (0:ℝ)<2 by norm_num)).ne']
    nlinarith only [sq_sqrt (show (0:ℝ)≤2 by norm_num)]
  calc
    _ ≤ ∑ b ∈ range L, ((18/25:ℝ)*factor*(2*decay))*mode (q+b+1) := sum_le_sum lo
    _ = ((18/25:ℝ)*factor*(2*decay))*(∑ b ∈ range L, mode (q+b+1)) := by rw [mul_sum]
    _ ≤ ((18/25:ℝ)*factor*(2*decay))*(mode (q+L)/(1-decay)) :=
      mul_le_mul_of_nonneg_left (sum_steps q L nonneg step) (by have := decay_nonneg; positivity)
    _ = ((18/25:ℝ)*√2/(1-decay))*(factor*mode (q+L)) := by rw [hd]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right PairOccupancy.prefix_multiplier.le
      (mul_nonneg fac (nonneg _))

/-- Every density power in either orientation of D6 is attenuated by
at least the common geometric factor when its density is halved. -/
theorem half_density_decay {x γ : ℝ} (hx : 0 ≤ x) (hγ : 1/2 ≤ γ) :
    (x/2)^γ ≤ decay*x^γ := by
  rw [Real.div_rpow hx (by norm_num)]
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hγ
  rw [← Real.sqrt_eq_rpow] at h
  unfold decay
  rw [inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) h

/-- The three D6 modes have one of the two binary growth rates as the
product bit increases, with all height factors absorbed into the
coefficients. -/
theorem binary_mode_step {a b : ℝ} (ha : 0 ≤ a) (t : ℕ) :
    a*(2:ℝ)^t+b*(√(2:ℝ))^t ≤ decay*(a*(2:ℝ)^(t+1)+b*(√(2:ℝ))^(t+1)) := by
  have ds : decay*√(2:ℝ) = 1 := by
    unfold decay
    exact inv_mul_cancel₀ (sqrt_pos.mpr (show (0:ℝ)<2 by norm_num)).ne'
  have d₂ : decay*2 ≥ 1 := by
    calc
      _ ≥ decay*√(2:ℝ) := mul_le_mul_of_nonneg_left
        (le_trans (le_of_lt sqrt_two_lt_three_halves) (by norm_num)) decay_nonneg
      _ = 1 := ds
  simp only [pow_succ]
  rw [show decay*(a*((2:ℝ)^t*2)+b*(√(2:ℝ)^t*√2)) =
      (a*2^t)*(decay*2)+(b*√(2:ℝ)^t)*(decay*√2) by ring,ds,mul_one]
  exact add_le_add_left (le_mul_of_one_le_right (by positivity) d₂) _

theorem location_factor_upper : √(0.75:ℝ) ≤ 0.867 :=
  (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)

/-- In an early modulus bin the full binary interval itself supplies
the occupancy bound with modulus density one. -/
theorem trivial_bin_count {support : Finset (Finset ℕ)}
    (positive : ∀ d ∈ moduli support, 0 < d) (r : ℕ) :
    ((bin support r).card:ℝ) ≤ (2:ℝ)^r := by
  have le := card_le_card (AdaptivePairDensity.box positive r)
  rw [Nat.card_Ico, two_mul, Nat.add_sub_cancel] at le
  exact_mod_cast le

/-- The same support partition used by the two rectangles supplies
the common weighted occupancy of every priced modulus bit. -/
theorem bin_occupancy {q r : ℕ} (theta : Theta4) (qmin : 47 ≤ q)
    {Q : Finset ℕ} {support : Finset (Finset ℕ)}
    (Qbox : Q ⊆ Ico (2^q) (2*2^q)) (prime : ∀ p ∈ Q, p.Prime)
    (positive : ∀ d ∈ moduli support, 0 < d)
    {eta : ℝ} (count : ((bin support r).card:ℝ) ≤ eta*(2:ℝ)^r)
    {w₀ w₁ : ℕ → ℝ}
    (hw₀ : ∀ k ∈ lowBit Q (bin support r) (q+r),
      w₀ k ≤ AdaptivePairLocation.weight ((k:ℝ)/(2:ℝ)^(q+r)))
    (hw₁ : ∀ k ∈ highBit Q (bin support r) (q+r),
      w₁ k ≤ AdaptivePairLocation.weight ((k:ℝ)/(2:ℝ)^(q+r+1))) :
    (∑ k ∈ lowBit Q (bin support r) (q+r), w₀ k)/(2:ℝ)^(q+r) +
      2*(∑ k ∈ highBit Q (bin support r) (q+r), w₁ k)/(2:ℝ)^(q+r+1)
      ≤ 0.75*(1.001/(0.69*(q:ℝ)))*eta :=
  AdaptivePairOccupancy.joint_occupancy_of_weights theta qmin Qbox
    (AdaptivePairDensity.box positive r) prime count hw₀ hw₁

theorem bin_unweighted_occupancy {q r : ℕ} (theta : Theta4) (qmin : 40 ≤ q)
    {Q : Finset ℕ} {support : Finset (Finset ℕ)}
    (Qbox : Q ⊆ Ico (2^q) (2*2^q)) (prime : ∀ p ∈ Q, p.Prime)
    {eta : ℝ} (count : ((bin support r).card:ℝ) ≤ eta*(2:ℝ)^r) :
    ((lowBit Q (bin support r) (q+r)).card:ℝ)/(2:ℝ)^(q+r) +
      2*((highBit Q (bin support r) (q+r)).card:ℝ)/(2:ℝ)^(q+r+1)
      ≤ (1.001/(0.69*(q:ℝ)))*eta := by
  have sub : Q ⊆ (Ico (2^q) (2*2^q)).filter Nat.Prime :=
    fun x hx => mem_filter.mpr ⟨Qbox hx,prime x hx⟩
  have rho_count : (Q.card:ℝ) ≤ (1.001/(0.69*(q:ℝ)))*(2:ℝ)^q := by
    exact (Nat.cast_le.mpr (card_le_card sub)).trans
      (by simpa using OppermannP2.dyadic_prime_density theta qmin)
  exact AdaptivePairAxis.weighted_occupancy Q (bin support r) q r
    (by positivity) rho_count count

/-- The final fifteen binary modulus bins in the order used by the
support profile. -/
theorem last_fifteen_eq (B : ℕ) (big : 15 ≤ B) (price : ℕ → ℝ) :
    (∑ b ∈ Ico (B-15) B, price b) = ∑ k ∈ Icc 1 15, price (B-k) := by
  have eq : Icc (1:ℕ) 15 = Ico 1 16 := by
    ext k
    simp only [mem_Icc,mem_Ico]
    omega
  rw [eq, sum_Ico_reflect price 1 (n := B) (by omega)]
  rw [show B + 1 - 16 = B - 15 by omega, Nat.add_sub_cancel]

/-- Combine the prefix estimate with the signed error in each of the
fifteen terminal bins. Each tail price is supplied by the selected
support moment and two-bit rectangle comparison. -/
theorem aggregation_bound (q B : ℕ) (big : 15 ≤ B)
    {contribution mode tailPrice : ℕ → ℝ} {factor : ℝ}
    (fac : 0 ≤ factor) (nonneg : ∀ t, 0 ≤ mode t)
    (step : ∀ b < B-15, mode (q+b) ≤ decay*mode (q+b+1))
    (hprefix : ∀ b < B-15, |contribution b| ≤
      (18/25:ℝ)*factor*(mode (q+b)+decay*mode (q+b+1)))
    (tail : ∀ k ∈ Icc 1 15, |contribution (B-k)| ≤ tailPrice k) :
    |∑ b ∈ range B, contribution b| ≤
      (7/2:ℝ)*(factor*mode (q+(B-15))) + ∑ k ∈ Icc 1 15, tailPrice k := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← sum_range_add_sum_Ico (fun b => |contribution b|) (Nat.sub_le B 15)]
  rw [last_fifteen_eq B big]
  exact add_le_add (prefix_bound q (B-15) fac nonneg step hprefix) (sum_le_sum tail)

/-- The combined analytic bill for the actual clipped pair
discrepancy at one sieve level. Prefix and tail mode inequalities
can use different choices where the replay does. -/
theorem aggregate_clipped_box {n A p q j B : ℕ} (pmin : 47 ≤ p) (pqlt : p < q)
    (big : 15 ≤ B) (level : j ≤ 4*B)
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : Brackets (quarterPrefix (AdaptivePairHarmonic.cut p)) rows)
    {mode tailPrice : ℕ → ℝ} {factor : ℝ}
    (fac : 0 ≤ factor) (nonneg : ∀ t, 0 ≤ mode t)
    (step : ∀ b < B-15, mode (q+b) ≤ decay*mode (q+b+1)) :
    let P := FinePrimeMass.block (4*AdaptivePairHarmonic.lower p) (4*AdaptivePairHarmonic.cut p)
    let Q := FinePrimeMass.block (16*q) (4*AdaptivePairHarmonic.cut q)
    (∀ b < B-15, |binRectangle n A P Q (rows false j) q b| ≤
      (18/25:ℝ)*factor*(mode (q+b)+decay*mode (q+b+1))) →
    (∀ k ∈ Icc 1 15, |binRectangle n A P Q (rows false j) q (B-k)| ≤ tailPrice k) →
    |halfTentRectangle n A ((AdaptivePairHarmonic.box p q).image (fun r => (r.1*r.2:ℕ)))
      (moduli (rows false j)) (fun _ => 1) AdaptiveWindow.sign| ≤
        (7/2:ℝ)*(factor*mode (q+(B-15))) + ∑ k ∈ Icc 1 15, tailPrice k := by
  intro P Q hprefix htail
  rw [on_clipped_box pmin pqlt (by omega : 2 ≤ B) level brackets]
  exact aggregation_bound q B big fac nonneg step hprefix htail

end

end OppermannP2.AdaptivePairAggregation
