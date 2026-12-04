import OppermannP2.FineD9

/-! The physical pair cells in the D9 ledger. The diagonal cell removes
equal primes and counts each remaining pair only once. -/

namespace OppermannP2.FineD9

open Finset Real LegendreP2
open LegendreP2.DyadicPrimeMass (Theta4)
open OppermannP2.HalfTable OppermannP2.SievePointwise
open ExplicitPrimeEstimates (ThetaRoot)

noncomputable def rectanglePairs (d e a b : ℕ) : Finset (ℕ × ℕ) :=
  (FinePrimeMass.block a (a+d) ×ˢ FinePrimeMass.block b (b+e)).filter (fun r => r.1 < r.2)

noncomputable def rangePairs (d a b : ℕ) : Finset (ℕ × ℕ) :=
  (FinePrimeMass.block a (a+d) ×ˢ FinePrimeMass.block b (b+d)).filter (fun r => r.1 < r.2)

noncomputable def pairs (a b : ℕ) : Finset (ℕ × ℕ) := rangePairs 1 a b

def rangeMassLowerWord (d a : ℕ) : ℕ := (FinePrimeMass.massLower scale a (a+d)).toNat

def massLowerWord (a : ℕ) : ℕ := rangeMassLowerWord 1 a

def maxReciprocalWord (a : ℕ) : ℕ := Elementary.up scale (2 ^ (a / 16))

private theorem Qpos : 0 < (scale : ℝ) := by norm_num [scale]

private theorem mass_lower (theta : Theta4) {d a : ℕ} (positive : 0 < d) (span : d ≤ 16)
    (h : 26 ≤ 69*a/1600) :
    (rangeMassLowerWord d a : ℝ) / scale ≤ ∑ p ∈ FinePrimeMass.block a (a+d), (p : ℝ)⁻¹ := by
  have env := (FinePrimeMass.rounded_mass theta scale (by omega : a < a+d)
    (by omega : a+d ≤ a+16) h).1
  have non : 0 ≤ FinePrimeMass.massLower scale a (a+d) := by
    unfold FinePrimeMass.massLower
    exact le_max_left _ _
  rw [rangeMassLowerWord, ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg non]
  exact (div_le_iff₀ Qpos).mpr (by simpa only [one_div, mul_comm] using env)

private theorem reciprocal_upper {d a p : ℕ} (ha : 16 < a)
    (hp : p ∈ FinePrimeMass.block a (a+d)) :
    (p : ℝ)⁻¹ ≤ (maxReciprocalWord a : ℝ) / scale := by
  let P := (2 : ℕ) ^ (a/16)
  have pp : 0 < P := by positivity
  have divMul : ((↑(a / 16 : ℕ)) : ℝ)*16 ≤ a := by exact_mod_cast Nat.div_mul_le_self a 16
  have pLow : (P : ℝ) ≤ p := by
    refine le_trans ?_ ((FinePrimeMass.mem_block ha (Nat.le_add_right a d)).mp hp).2.1
    unfold P FinePrimeMass.boundary
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      ((le_div_iff₀ (by norm_num : (0:ℝ)<16)).mpr divMul)
  calc
    _ ≤ ((P : ℝ))⁻¹ := inv_anti₀ (Nat.cast_pos.mpr pp) pLow
    _ ≤ _ := by
      rw [← one_div, div_le_div_iff₀ (Nat.cast_pos.mpr pp) Qpos, one_mul]
      exact_mod_cast (show scale ≤ maxReciprocalWord a * P from by
        unfold maxReciprocalWord
        change scale ≤ (scale ⌈/⌉ P) * P
        rw [Nat.mul_comm]
        exact (ceilDiv_le_iff_le_mul pp).mp le_rfl)

private theorem lt_pair_of_ranges {d e a b p q : ℕ} (ha : 16 < a) (disjoint : a+d ≤ b)
    (hp : p ∈ FinePrimeMass.block a (a+d)) (hq : q ∈ FinePrimeMass.block b (b+e)) : p < q := by
  have upper := (FinePrimeMass.mem_block ha (Nat.le_add_right a d)).mp hp
  have lower := (FinePrimeMass.mem_block (by omega : 16 < b) (Nat.le_add_right b e)).mp hq
  exact_mod_cast upper.2.2.trans_le ((boundary_mono disjoint).trans lower.2.1)

private theorem reciprocal_offDiag (B : Finset ℕ) (f : ℕ → ℝ) :
    (∑ r ∈ B.offDiag, f r.1 * f r.2) =
    ∑ p ∈ B, f p * ((∑ q ∈ B, f q) - f p) := by
  classical
  have form : B.offDiag = (B ×ˢ B).filter (fun r => r.1 ≠ r.2) := by
    ext r
    simp only [mem_offDiag, mem_filter, mem_product, and_assoc]
  rw [form, sum_filter, sum_product]
  apply sum_congr rfl
  intro p hp
  have h : (∑ q ∈ B, if p ≠ q then f q else 0) = (∑ q ∈ B, f q) - f p := by
    rw [← sum_filter]
    have filter : B.filter (fun q => p ≠ q) = B.erase p := by
      ext q
      simp [ne_comm, and_comm]
    rw [filter]
    exact (eq_sub_of_add_eq (sum_erase_add B f hp))
  have eq (q : ℕ) : (if p ≠ q then f p * f q else 0) = f p * (if p ≠ q then f q else 0) := by
    split_ifs <;> simp
  simp_rw [eq, ← mul_sum, h]

private theorem twice_ordered (B : Finset ℕ) (f : ℕ → ℝ) :
    2 * (∑ r ∈ (B ×ˢ B).filter (fun r => r.1 < r.2), f r.1 * f r.2) =
      ∑ r ∈ B.offDiag, f r.1 * f r.2 := by
  classical
  let low := (B ×ˢ B).filter (fun r => r.1 < r.2)
  let high := (B ×ˢ B).filter (fun r => r.2 < r.1)
  let swap := (Equiv.prodComm ℕ ℕ).toEmbedding
  have split : B.offDiag = low ∪ high := by
    ext r
    simp only [low, high, mem_offDiag, mem_union, mem_filter, mem_product]
    constructor
    · rintro ⟨h₁, h₂, ne⟩
      rcases lt_or_gt_of_ne ne with h | h
      · exact Or.inl ⟨⟨h₁,h₂⟩,h⟩
      · exact Or.inr ⟨⟨h₁,h₂⟩,h⟩
    · rintro (⟨⟨h₁,h₂⟩,h⟩ | ⟨⟨h₁,h₂⟩,h⟩)
      · exact ⟨h₁,h₂,h.ne⟩
      · exact ⟨h₁,h₂,h.ne'⟩
  have dis : Disjoint low high := disjoint_left.mpr (fun _ l h =>
    (not_lt_of_ge (mem_filter.mp l).2.le) (mem_filter.mp h).2)
  have swapEq : low.map swap = high := by
    ext ⟨p,q⟩
    simp only [low, high, swap, mem_map, mem_filter, mem_product, Equiv.toEmbedding_apply,
      Equiv.prodComm_apply]
    constructor
    · rintro ⟨⟨u,v⟩, ⟨⟨uB,vB⟩,uv⟩, eq⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨⟨vB,uB⟩,uv⟩
    · rintro ⟨⟨pB,qB⟩,qp⟩
      exact ⟨(q,p),⟨⟨qB,pB⟩,qp⟩,rfl⟩
  have even : (∑ r ∈ high, f r.1 * f r.2) = ∑ r ∈ low, f r.1 * f r.2 := by
    rw [←swapEq, sum_map]
    exact sum_congr rfl (fun r _ => mul_comm (f r.2) (f r.1))
  rw [split, sum_union dis, even]
  change 2 * (∑ r ∈ low, f r.1 * f r.2) = _
  rw [two_mul]

/-- Total product mass after the diagonal correction, before the cofactor
and score weights. The expression is exactly the extra factor two and the
subtracted reciprocal used by the archive. -/
private theorem reciprocal_rectangle_pair_lower {d e a b leftWord rightWord : ℕ}
    (start : 16 < a) (positive : 0 < d)
    (order : (a = b ∧ d = e ∧ leftWord = rightWord) ∨ a+d ≤ b)
    (left : (leftWord : ℝ)/scale ≤ ∑ p ∈ FinePrimeMass.block a (a+d), (p:ℝ)⁻¹)
    (right : (rightWord : ℝ)/scale ≤ ∑ p ∈ FinePrimeMass.block b (b+e), (p:ℝ)⁻¹) :
    ((leftWord : ℝ) / scale) *
        ((↑(rightWord - if a = b then maxReciprocalWord a else 0) : ℝ) / scale) /
        (if a = b then 2 else 1 : ℝ) ≤
      ∑ r ∈ rectanglePairs d e a b, (r.1 : ℝ)⁻¹ * (r.2 : ℝ)⁻¹ := by
  classical
  let f := fun p : ℕ => (p : ℝ)⁻¹
  let B := FinePrimeMass.block a (a+d)
  let L := (leftWord : ℝ) / scale
  have hL : L ≤ ∑ p ∈ B, f p := left
  have hn : 0 ≤ L := by dsimp [L]; positivity
  by_cases eq : a = b
  · obtain ⟨_,sameSpan,sameWord⟩ := order.resolve_right (by omega)
    subst b
    subst e
    subst rightWord
    simp only [ite_true]
    let C := (↑(leftWord - maxReciprocalWord a) : ℝ) / scale
    have hc : 0 ≤ C := by dsimp [C]; positivity
    have hDiff (p : ℕ) (hp : p ∈ B) : C ≤ (∑ q ∈ B, f q) - f p := by
      by_cases size : maxReciprocalWord a ≤ leftWord
      · dsimp only [C]
        rw [Nat.cast_sub size, sub_div]
        exact sub_le_sub hL (reciprocal_upper start hp)
      · dsimp only [C]
        rw [Nat.sub_eq_zero_of_le (le_of_not_ge size), Nat.cast_zero, zero_div]
        exact sub_nonneg.mpr (single_le_sum (fun q _ => inv_nonneg.mpr (Nat.cast_nonneg q)) hp)
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    change L * C ≤ (∑ r ∈ rectanglePairs d d a a, f r.1 * f r.2)*2
    rw [mul_comm _ (2 : ℝ), show rectanglePairs d d a a = (B ×ˢ B).filter (fun r => r.1 < r.2) by rfl,
      twice_ordered, reciprocal_offDiag]
    calc
      _ ≤ (∑ p ∈ B, f p) * C := mul_le_mul_of_nonneg_right hL hc
      _ = ∑ p ∈ B, f p * C := sum_mul ..
      _ ≤ _ := sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (hDiff p hp) (by dsimp [f]; positivity))
  · simp only [ite_eq_right eq, Nat.sub_zero, div_one]
    let B' := FinePrimeMass.block b (b+e)
    have allPairs : rectanglePairs d e a b = B ×ˢ B' := by
      unfold rectanglePairs
      apply filter_true_of_mem
      intro r hr
      exact lt_pair_of_ranges start (order.resolve_left (fun h => eq h.1))
        (mem_product.mp hr).1 (mem_product.mp hr).2
    have hR : (rightWord : ℝ)/scale ≤ ∑ q ∈ B', f q := right
    rw [allPairs, sum_product]
    change L * ((rightWord : ℝ) / scale) ≤ ∑ p ∈ B, ∑ q ∈ B', f p * f q
    simp only [← mul_sum, ← sum_mul]
    exact mul_le_mul hL hR (by positivity) (sum_nonneg (fun p _ => by dsimp [f]; positivity))

theorem reciprocal_pair_lower (theta : Theta4) {a b : ℕ} (hab : a ≤ b)
    (la : 26 ≤ 69*a/1600) (lb : 26 ≤ 69*b/1600) :
    ((massLowerWord a : ℝ) / scale) *
        ((↑(massLowerWord b - if a = b then maxReciprocalWord a else 0) : ℝ) / scale) /
        (if a = b then 2 else 1 : ℝ) ≤
      ∑ r ∈ pairs a b, (r.1 : ℝ)⁻¹ * (r.2 : ℝ)⁻¹ := by
  exact reciprocal_rectangle_pair_lower (by omega) (by decide : 0<1)
    ((eq_or_lt_of_le hab).imp (fun h => by subst b; exact ⟨rfl,rfl,rfl⟩) (by omega))
    (mass_lower theta (by decide) (by decide) la) (mass_lower theta (by decide) (by decide) lb)

def rangePairCutoff (d a : ℕ) : ℕ := (a+d+3)/4

def pairCutoff (a : ℕ) : ℕ := rangePairCutoff 1 a

def rectanglePairAddress (d e offset a b : ℕ) : ℕ := offset + ((a+d) + (b+e))

def rangePairAddress (d offset a b : ℕ) : ℕ := offset + ((a+d) + (b+d))

def pairAddress (offset a b : ℕ) : ℕ := rangePairAddress 1 offset a b

/-- The rounded physical credit from the two reciprocal mass words. -/
def rectanglePairCreditWord (t : Table) (d e offset z J Y a b leftWord rightWord : ℕ) : ℕ :=
  let right := rightWord - (if a = b then maxReciprocalWord a else 0)
  let gap := 4 * (J - Y) - ((a+d) + (b+e))
  let ratio := 27 ^ 4
  (leftWord * right * (scale - t false (rectanglePairAddress d e offset a b)) * z * ratio * gap) /
    (scale ^ 2 * rangePairCutoff d a * (ratio + 11) * 4 * Y * (if a = b then 2 else 1))

/-- A physical readout at a later sieve checkpoint uses its own volume. -/
def rectanglePairCreditAt (t : Table) (v d e offset z J Y a b leftWord rightWord : ℕ) : ℕ :=
  let right := rightWord - (if a = b then maxReciprocalWord a else 0)
  let gap := 4 * (J - Y) - ((a+d) + (b+e))
  let ratio := 27 ^ 4
  (leftWord * right * (scale - t false (rectanglePairAddress d e offset a b)) * z * ratio * gap) /
    (scale ^ 2 * v * (ratio + 11) * 4 * Y * (if a = b then 2 else 1))

/-- The rounded physical credit using a common span on both prime axes. -/
def rangePairCreditWord (t : Table) (d offset z J Y a b : ℕ) : ℕ :=
  let right := rangeMassLowerWord d b - (if a = b then maxReciprocalWord a else 0)
  let gap := 4 * (J - Y) - ((a+d) + (b+d))
  let ratio := 27 ^ 4
  (rangeMassLowerWord d a * right * (scale - t false (rangePairAddress d offset a b)) * z * ratio * gap) /
    (scale ^ 2 * rangePairCutoff d a * (ratio + 11) * 4 * Y * (if a = b then 2 else 1))

def pairCreditWord (t : Table) (offset z J Y a b : ℕ) : ℕ :=
  rangePairCreditWord t 1 offset z J Y a b

private theorem vol_eq (n z : ℕ) :
    halfTableVolume n z = (halfRadius n : ℝ) * Volume.sieveVolume (DyadicPrimeMass.boundary z) := by
  have primes : quarterPrefix z = Volume.sievePrimes (DyadicPrimeMass.boundary z) := by
    ext p
    rw [mem_quarterPrefix, Volume.mem_sievePrimes]
  rw [halfTableVolume, Volume.sieveVolume, primes]

/-- Reciprocal Euler-volume transport between the two cutoffs of a pair tile. -/
def QuarterVolumeRatio : Prop :=
  ∀ {z v : ℕ}, 160 ≤ z → z ≤ v →
    (z:ℝ)/v*(27^4/(27^4+11):ℝ) ≤
      Volume.sieveVolume (DyadicPrimeMass.boundary v) /
        Volume.sieveVolume (DyadicPrimeMass.boundary z)

theorem relVolume_of_ratio (ratio : QuarterVolumeRatio) {n z v : ℕ}
    (hz : 160 ≤ z) (hv : z ≤ v) :
    ((z : ℝ) / v * (27 ^ 4 / (27 ^ 4 + 11))) * halfTableVolume n z ≤ halfTableVolume n v := by
  simp only [vol_eq]
  have cmp := (le_div_iff₀ (Volume.sieveVolume_pos (DyadicPrimeMass.boundary z))).mp (ratio hz hv)
  calc
    _ = (halfRadius n : ℝ) *
        (((z : ℝ) / v * (27 ^ 4 / (27 ^ 4 + 11))) * Volume.sieveVolume (DyadicPrimeMass.boundary z)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left cmp (Nat.cast_nonneg _)

theorem quarterVolumeRatio_of_root (theta : Theta4) (root : ThetaRoot) : QuarterVolumeRatio :=
  fun {_ _} hz hv => ExplicitPrimeEstimates.quarter_product_ratio theta root hz hv

private theorem relVolume (theta : Theta4) (root : ThetaRoot) {n z v : ℕ}
    (hz : 160 ≤ z) (hv : z ≤ v) :
    ((z : ℝ) / v * (27 ^ 4 / (27 ^ 4 + 11))) * halfTableVolume n z ≤ halfTableVolume n v :=
  relVolume_of_ratio (quarterVolumeRatio_of_root theta root) hz hv

private theorem volume_nonneg' (n z : ℕ) : 0 ≤ halfTableVolume n z := by
  rw [vol_eq]
  exact mul_nonneg (Nat.cast_nonneg _) (Volume.sieveVolume_pos _).le

private theorem pair_score_cap {d e p q a b : ℕ} (ha : 16 < a) (hb : 16 < b)
    (hp : p ∈ FinePrimeMass.block a (a+d)) (hq : q ∈ FinePrimeMass.block b (b+e)) :
    score p + score q ≤ (↑((a+d)+(b+e)) : ℝ) / 4 := by
  rw [Nat.cast_add, add_div]
  exact add_le_add (block_score ha (Nat.le_add_right ..) hp) (block_score hb (Nat.le_add_right ..) hq)

private theorem pair_cutoff_strict {d a p : ℕ} (ha : 16 < a)
    (hp : p ∈ FinePrimeMass.block a (a+d)) :
    (p : ℝ) < DyadicPrimeMass.boundary (rangePairCutoff d a) := by
  have upper := (FinePrimeMass.mem_block ha (Nat.le_add_right a d)).mp hp
  rw [← boundary_quarter]
  refine upper.2.2.trans_le (boundary_mono ?_)
  unfold rangePairCutoff
  omega

private theorem pair_address_valid {d e a b p q offset : ℕ} (ha : 16 < a)
    (hb : 16 < b) (hp : p ∈ FinePrimeMass.block a (a+d)) (hq : q ∈ FinePrimeMass.block b (b+e)) :
    0 < p*q ∧ (p*q)^16 * 2^offset ≤ 2 ^ rectanglePairAddress d e offset a b := by
  obtain ⟨hp0, ps⟩ := block_pow ha (Nat.le_add_right ..) hp
  obtain ⟨hq0, qs⟩ := block_pow hb (Nat.le_add_right ..) hq
  refine ⟨Nat.mul_pos hp0 hq0, ?_⟩
  unfold rectanglePairAddress
  rw [mul_pow, Nat.add_comm offset, pow_add, pow_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul ps qs)

private theorem refund_tile {n left width offset d e a b J Y v : ℕ} {t : Table}
    (hn : 2 ≤ n) (small : 640 ≤ a) (order : a ≤ b) (jy : Y ≤ J)
    (cutoff : rangePairCutoff d a ≤ v)
    (live : rectanglePairAddress d e offset a b < width)
    (table : Bounds offset n left width (quarterPrefix v) t) :
    let c := (↑(4 * (J-Y) - ((a+d)+(b+e)) : ℕ) : ℝ) / 4
    halfTableVolume n v * (1 - (t false (rectanglePairAddress d e offset a b) : ℝ) / scale) *
      (c * ∑ r ∈ rectanglePairs d e a b, (r.1 : ℝ)⁻¹ * (r.2 : ℝ)⁻¹) ≤
    ∑ r ∈ rectanglePairs d e a b, SieveMass.pairRefundMass n left J Y r := by
  let c := (↑(4 * (J-Y) - ((a+d)+(b+e)) : ℕ) : ℝ) / 4
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have addresses (r : ℕ × ℕ) (hr : r ∈ rectanglePairs d e a b) :
      0 < r.1*r.2 ∧ (r.1*r.2)^16 * 2^offset ≤ 2^rectanglePairAddress d e offset a b :=
    pair_address_valid (by omega) (by omega)
      (mem_product.mp (mem_filter.mp hr).1).1 (mem_product.mp (mem_filter.mp hr).1).2
  have use_credit (r : ℕ × ℕ) (hr : r ∈ rectanglePairs d e a b) :
      c * SieveMass.cofactorMass n left (r.1*r.2) (DyadicPrimeMass.boundary v) ≤
        SieveMass.pairRefundMass n left J Y r := by
    obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp hr).1
    have bigger : DyadicPrimeMass.boundary (rangePairCutoff d a) ≤ DyadicPrimeMass.boundary v := by
      rw [←boundary_quarter,←boundary_quarter]
      exact boundary_mono (by omega)
    apply SieveMass.pairRefund_bound n left J Y (DyadicPrimeMass.boundary v) c r
      ((pair_cutoff_strict (by omega) hp).trans_le bigger)
    have scores := pair_score_cap (by omega) (by omega) hp hq
    by_cases fit : (a+d)+(b+e) ≤ 4 * (J-Y)
    · apply le_max_of_le_right
      dsimp only [c]
      rw [Nat.cast_sub fit, Nat.cast_mul, Nat.cast_sub jy]
      push_cast at *
      linarith only [scores]
    · have zero : 4 * (J-Y) - ((a+d)+(b+e)) = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge fit)
      exact (show c = 0 by simp [c, zero]).le.trans (le_max_left _ _)
  have factored : (∑ r ∈ rectanglePairs d e a b, c / ((r.1*r.2 : ℕ) : ℝ)) =
      c * ∑ r ∈ rectanglePairs d e a b, (r.1 : ℝ)⁻¹ * (r.2 : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro r _
    rw [div_eq_mul_inv, Nat.cast_mul, mul_inv_rev, mul_comm ((r.2 : ℝ)⁻¹)]
  have lower := refund_block_sound hn live table (rectanglePairs d e a b) (fun _ => c) addresses (fun _ _ => hc)
  rw [factored] at lower
  exact lower.trans (sum_le_sum use_credit)


/-- The archived sixteenth-bit integer invoice is a lower bound for the
actual pair credit, after changing the sieve volume to the main cutoff. -/
theorem rectanglePairCreditAt_sound (ratio : QuarterVolumeRatio)
    {n left width offset z J Y d e a b leftWord rightWord v : ℕ} {t : Table}
    (hn : 2 ≤ n) (hz : 160 ≤ z) (start : 4*z ≤ a)
    (positive : 0 < d) (order : (a = b ∧ d = e ∧ leftWord = rightWord) ∨ a+d ≤ b)
    (massL : (leftWord : ℝ)/scale ≤ ∑ p ∈ FinePrimeMass.block a (a+d), (p:ℝ)⁻¹)
    (massR : (rightWord : ℝ)/scale ≤ ∑ p ∈ FinePrimeMass.block b (b+e), (p:ℝ)⁻¹)
    (ypos : 0 < Y) (jy : Y ≤ J) (live : rectanglePairAddress d e offset a b < width)
    (cutoff : rangePairCutoff d a ≤ v) (table : Bounds offset n left width (quarterPrefix v) t) :
    (rectanglePairCreditAt t v d e offset z J Y a b leftWord rightWord : ℝ) * Y * halfTableVolume n z ≤
      (scale : ℝ) * ∑ r ∈ rectanglePairs d e a b, SieveMass.pairRefundMass n left J Y r := by
  let err := t false (rectanglePairAddress d e offset a b)
  let right := rightWord - (if a = b then maxReciprocalWord a else 0)
  let gap := 4 * (J - Y) - ((a+d) + (b+e))
  let c := (gap : ℝ) / 4
  let diag : ℕ := if a = b then 2 else 1
  let R := ((leftWord : ℝ) / scale) * ((right : ℝ) / scale) / (diag : ℝ)
  have minCut : z ≤ v := (show z ≤ rangePairCutoff d a by unfold rangePairCutoff; omega).trans cutoff
  have vpos : 0 < (v : ℝ) := by exact_mod_cast (show 0 < v by omega)
  have yposR : 0 < (Y : ℝ) := Nat.cast_pos.mpr ypos
  have dp : 0 < diag := by dsimp [diag]; split_ifs <;> decide
  have dpos : 0 < (diag : ℝ) := Nat.cast_pos.mpr dp
  have hnR : 0 ≤ R := by dsimp only [R]; positivity
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have ab : a ≤ b := by rcases order with ⟨same,_,_⟩|lt <;> omega
  have lo := reciprocal_rectangle_pair_lower (by omega) positive order massL massR
  have loR : R ≤ ∑ r ∈ rectanglePairs d e a b, (r.1 : ℝ)⁻¹ * (r.2 : ℝ)⁻¹ := by
    simpa only [R, right, diag, Nat.cast_ite, Nat.cast_ofNat, Nat.cast_one] using lo
  by_cases fits : err ≤ scale
  · have good : 0 ≤ (1 - (err : ℝ) / scale) :=
      sub_nonneg.mpr ((div_le_one Qpos).mpr (Nat.cast_le.mpr fits))
    have lower := refund_tile hn (by omega : 640 ≤ a) ab jy cutoff live table
    change halfTableVolume n v * (1 - (err : ℝ) / scale) *
        (c * ∑ r ∈ rectanglePairs d e a b, (r.1 : ℝ)⁻¹ * (r.2 : ℝ)⁻¹) ≤ _ at lower
    have combined : R * (halfTableVolume n v * (1 - (err : ℝ) / scale) * c) ≤
          ∑ r ∈ rectanglePairs d e a b, SieveMass.pairRefundMass n left J Y r := calc
      _ ≤ (∑ r ∈ rectanglePairs d e a b, (r.1 : ℝ)⁻¹ * (r.2 : ℝ)⁻¹) *
          (halfTableVolume n v * (1 - (err : ℝ) / scale) * c) :=
        mul_le_mul_of_nonneg_right loR (mul_nonneg (mul_nonneg (volume_nonneg' n v) good) hc)
      _ = halfTableVolume n v * (1 - (err : ℝ) / scale) *
          (c * ∑ r ∈ rectanglePairs d e a b, (r.1 : ℝ)⁻¹ * (r.2 : ℝ)⁻¹) := by ring
      _ ≤ _ := lower
    let top := leftWord * right * (scale - err) * z * 27^4 * gap
    let bottom := scale^2 * v * (27^4 + 11) * 4 * Y * diag
    have pos : 0 < bottom := by
      dsimp only [bottom]
      have : 0 < v := by omega
      have : 0 < scale := by decide
      positivity
    have floor : (rectanglePairCreditAt t v d e offset z J Y a b leftWord rightWord : ℝ) ≤ (top : ℝ) / bottom := by
      change ((top / bottom : ℕ) : ℝ) ≤ _
      exact (le_div_iff₀ (Nat.cast_pos.mpr pos)).mpr (by exact_mod_cast Nat.div_mul_le_self top bottom)
    have hV := relVolume_of_ratio ratio (n := n) hz minCut
    calc
      _ ≤ ((top : ℝ) / bottom) * Y * halfTableVolume n z :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right floor yposR.le) (volume_nonneg' n z)
      _ = (scale : ℝ) * (R * ((((z : ℝ) / v * (27^4 / (27^4+11))) * halfTableVolume n z) *
          (1 - (err : ℝ) / scale) * c)) := by
        dsimp only [top,bottom,R,c]
        push_cast [Nat.cast_sub fits]
        field_simp [Qpos.ne', vpos.ne', yposR.ne', dpos.ne']
        try ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hV good) hc) hnR).trans combined) Qpos.le
  · have zero : scale - err = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge fits)
    have word : rectanglePairCreditAt t v d e offset z J Y a b leftWord rightWord = 0 := by
      dsimp [rectanglePairCreditAt, err] at *
      simp only [zero, mul_zero, zero_mul, Nat.zero_div]
    rw [word, Nat.cast_zero, zero_mul, zero_mul]
    exact mul_nonneg Qpos.le (sum_nonneg (fun r _ =>
      mul_nonneg (le_max_left _ _) (SieveMass.cofactorMass_nonneg ..)))

theorem rectanglePairCreditWord_sound (ratio : QuarterVolumeRatio)
    {n left width offset z J Y d e a b leftWord rightWord : ℕ} {t : Table}
    (hn : 2 ≤ n) (hz : 160 ≤ z) (start : 4*z ≤ a)
    (positive : 0 < d) (order : (a = b ∧ d = e ∧ leftWord = rightWord) ∨ a+d ≤ b)
    (massL : (leftWord : ℝ)/scale ≤ ∑ p ∈ FinePrimeMass.block a (a+d), (p:ℝ)⁻¹)
    (massR : (rightWord : ℝ)/scale ≤ ∑ p ∈ FinePrimeMass.block b (b+e), (p:ℝ)⁻¹)
    (ypos : 0 < Y) (jy : Y ≤ J) (live : rectanglePairAddress d e offset a b < width)
    (table : Bounds offset n left width (quarterPrefix (rangePairCutoff d a)) t) :
    (rectanglePairCreditWord t d e offset z J Y a b leftWord rightWord : ℝ) * Y * halfTableVolume n z ≤
      (scale : ℝ) * ∑ r ∈ rectanglePairs d e a b, SieveMass.pairRefundMass n left J Y r :=
  rectanglePairCreditAt_sound ratio hn hz start positive order massL massR ypos jy live le_rfl table

theorem rangePairCreditWord_sound_of_ratio (theta : Theta4) (ratio : QuarterVolumeRatio)
    {n left width offset z J Y d a b : ℕ} {t : Table}
    (hn : 2 ≤ n) (hz : 160 ≤ z) (start : 4*z ≤ a)
    (positive : 0 < d) (span : d ≤ 16) (order : a = b ∨ a+d ≤ b)
    (ypos : 0 < Y) (jy : Y ≤ J) (live : rangePairAddress d offset a b < width)
    (table : Bounds offset n left width (quarterPrefix (rangePairCutoff d a)) t) :
    (rangePairCreditWord t d offset z J Y a b : ℝ) * Y * halfTableVolume n z ≤
      (scale : ℝ) * ∑ r ∈ rangePairs d a b, SieveMass.pairRefundMass n left J Y r := by
  have ab : a ≤ b := by omega
  exact rectanglePairCreditWord_sound (d:=d) (e:=d) (a:=a) (b:=b) ratio hn hz start positive
    (order.imp (fun eq => by subst b; exact ⟨rfl,rfl,rfl⟩) id)
    (mass_lower theta positive span (by omega)) (mass_lower theta positive span (by omega)) ypos jy live table

theorem rangePairCreditWord_sound (theta : Theta4) (root : ThetaRoot)
    {n left width offset z J Y d a b : ℕ} {t : Table}
    (hn : 2 ≤ n) (hz : 160 ≤ z) (start : 4*z ≤ a)
    (positive : 0 < d) (span : d ≤ 16) (order : a = b ∨ a+d ≤ b)
    (ypos : 0 < Y) (jy : Y ≤ J) (live : rangePairAddress d offset a b < width)
    (table : Bounds offset n left width (quarterPrefix (rangePairCutoff d a)) t) :
    (rangePairCreditWord t d offset z J Y a b : ℝ) * Y * halfTableVolume n z ≤
      (scale : ℝ) * ∑ r ∈ rangePairs d a b, SieveMass.pairRefundMass n left J Y r :=
  rangePairCreditWord_sound_of_ratio theta (quarterVolumeRatio_of_root theta root) hn hz start positive span order ypos jy live table

theorem pairCreditWord_sound_of_ratio (theta : Theta4) (ratio : QuarterVolumeRatio)
    {n left width offset z J Y a b : ℕ} {t : Table}
    (hn : 2 ≤ n) (hz : 160 ≤ z) (start : 4*z ≤ a) (order : a ≤ b)
    (ypos : 0 < Y) (jy : Y ≤ J) (live : pairAddress offset a b < width)
    (table : Bounds offset n left width (quarterPrefix (pairCutoff a)) t) :
    (pairCreditWord t offset z J Y a b : ℝ) * Y * halfTableVolume n z ≤
      (scale : ℝ) * ∑ r ∈ pairs a b, SieveMass.pairRefundMass n left J Y r :=
  rangePairCreditWord_sound_of_ratio theta ratio hn hz start (by decide : 0 < 1) (by decide : 1 ≤ 16)
    (by omega) ypos jy live table

theorem pairCreditWord_sound (theta : Theta4) (root : ThetaRoot)
    {n left width offset z J Y a b : ℕ} {t : Table}
    (hn : 2 ≤ n) (hz : 160 ≤ z) (start : 4*z ≤ a) (order : a ≤ b)
    (ypos : 0 < Y) (jy : Y ≤ J) (live : pairAddress offset a b < width)
    (table : Bounds offset n left width (quarterPrefix (pairCutoff a)) t) :
    (pairCreditWord t offset z J Y a b : ℝ) * Y * halfTableVolume n z ≤
      (scale : ℝ) * ∑ r ∈ pairs a b, SieveMass.pairRefundMass n left J Y r :=
  pairCreditWord_sound_of_ratio theta (quarterVolumeRatio_of_root theta root) hn hz start order ypos jy live table

private theorem index_of_bin_eq {p a b : ℕ} (ha : p ∈ bin a) (hb : p ∈ bin b) : a = b := by
  have pa := mem_Ioc.mp (mem_filter.mp ha).1
  have pb := mem_Ioc.mp (mem_filter.mp hb).1
  apply le_antisymm
  · by_contra! h
    exact (not_lt_of_ge (pb.2.trans (Nat.floor_mono (boundary_mono h)))) pa.1
  · by_contra! h
    exact (not_lt_of_ge (pa.2.trans (Nat.floor_mono (boundary_mono h)))) pb.1

theorem pairedTiles_disjoint (tiles : Finset (ℕ × ℕ)) :
    Set.PairwiseDisjoint (↑tiles : Set (ℕ × ℕ)) (fun i => pairs i.1 i.2) := by
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro r ri rj
  obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp ri).1
  obtain ⟨c,d⟩ := mem_product.mp (mem_filter.mp rj).1
  exact ne (Prod.ext (index_of_bin_eq a c) (index_of_bin_eq b d))

/-- The kept tile indices in the physical part of the archived pair loop.
The two filters impose the finite table support and positive score credit. -/
def physicalTiles (width offset z J Y top : ℕ) : Finset (ℕ × ℕ) :=
  (Ico (4*z) (4*top) ×ˢ Ico (4*z) (4*Y)).filter (fun i =>
    i.1 ≤ i.2 ∧ pairAddress offset i.1 i.2 < width ∧
    (i.1+1) + (i.2+1) < 4*(J-Y))

/-- Sum certified tile credits on a common finite set. This formulation
also permits a group to be compared with another lower bound for the
same actual prime pairs. -/
theorem pairTileSum_sound_of_ratio (theta : Theta4) (ratio : QuarterVolumeRatio)
    {n left width offset z J Y : ℕ} (hn : 2 ≤ n) (hz : 160 ≤ z)
    (ypos : 0 < Y) (jy : Y ≤ J) (tiles : Finset (ℕ × ℕ)) (t : ℕ → Table)
    (included : ∀ i ∈ tiles, 4*z ≤ i.1 ∧ i.1 ≤ i.2 ∧ pairAddress offset i.1 i.2 < width)
    (table : ∀ i ∈ tiles, Bounds offset n left width (quarterPrefix (pairCutoff i.1)) (t (pairCutoff i.1))) :
    ((∑ i ∈ tiles, pairCreditWord (t (pairCutoff i.1)) offset z J Y i.1 i.2 : ℕ) : ℝ) * Y *
      halfTableVolume n z ≤ (scale : ℝ) * ∑ r ∈ tiles.biUnion (fun i => pairs i.1 i.2),
        SieveMass.pairRefundMass n left J Y r := by
  rw [Nat.cast_sum, sum_mul, sum_mul, sum_biUnion (pairedTiles_disjoint tiles), mul_sum]
  exact sum_le_sum (fun i hi =>
    pairCreditWord_sound_of_ratio theta ratio hn hz (included i hi).1 (included i hi).2.1 ypos jy
      (included i hi).2.2 (table i hi))

theorem pairTileSum_sound (theta : Theta4) (root : ThetaRoot)
    {n left width offset z J Y : ℕ} (hn : 2 ≤ n) (hz : 160 ≤ z)
    (ypos : 0 < Y) (jy : Y ≤ J) (tiles : Finset (ℕ × ℕ)) (t : ℕ → Table)
    (included : ∀ i ∈ tiles, 4*z ≤ i.1 ∧ i.1 ≤ i.2 ∧ pairAddress offset i.1 i.2 < width)
    (table : ∀ i ∈ tiles, Bounds offset n left width (quarterPrefix (pairCutoff i.1)) (t (pairCutoff i.1))) :
    ((∑ i ∈ tiles, pairCreditWord (t (pairCutoff i.1)) offset z J Y i.1 i.2 : ℕ) : ℝ) * Y *
      halfTableVolume n z ≤ (scale : ℝ) * ∑ r ∈ tiles.biUnion (fun i => pairs i.1 i.2),
        SieveMass.pairRefundMass n left J Y r :=
  pairTileSum_sound_of_ratio theta (quarterVolumeRatio_of_root theta root) hn hz ypos jy tiles t included table

/-- The total physical pair refund in the archived tile mask fits below
the corresponding D9 term of an actual half window. -/
theorem physicalTiles_sound (theta : Theta4) (root : ThetaRoot)
    {n left width offset z J Y top : ℕ} (hn : 2 ≤ n) (ha : 1 ≤ left) (hz : 160 ≤ z)
    (ypos : 0 < Y) (jy : Y ≤ J) (t : ℕ → Table)
    (table : ∀ i ∈ physicalTiles width offset z J Y top,
        Bounds offset n left width (quarterPrefix (pairCutoff i.1)) (t (pairCutoff i.1))) :
    ((∑ i ∈ physicalTiles width offset z J Y top,
      pairCreditWord (t (pairCutoff i.1)) offset z J Y i.1 i.2 : ℕ) : ℝ) * Y * halfTableVolume n z ≤
    (scale : ℝ) * ∑ m ∈ SievePointwise.halfSupport n left (DyadicPrimeMass.boundary z),
      halfTent n left m * SievePointwise.refund J Y m := by
  let tiles := physicalTiles width offset z J Y top
  let P := tiles.biUnion (fun i => pairs i.1 i.2)
  have relation (i : ℕ × ℕ) (hi : i ∈ tiles) :
      4*z ≤ i.1 ∧ i.1 ≤ i.2 ∧ pairAddress offset i.1 i.2 < width := by
    have h := mem_filter.mp hi
    exact ⟨(mem_Ico.mp (mem_product.mp h.1).1).1, h.2.1, h.2.2.1⟩
  have price := pairTileSum_sound theta root hn hz ypos jy tiles t relation table
  have good (r : ℕ × ℕ) (hr : r ∈ P) : r.1.Prime ∧ r.2.Prime ∧ r.1 < r.2 ∧
      DyadicPrimeMass.boundary z ≤ (r.1 : ℝ) := by
    obtain ⟨i, hi, tile⟩ := mem_biUnion.mp hr
    have l := relation i hi
    obtain ⟨small, large⟩ := mem_product.mp (mem_filter.mp tile).1
    have bp := (FinePrimeMass.mem_block (by omega : 16 < i.1) (Nat.le_succ _)).mp small
    have bq := (FinePrimeMass.mem_block (by omega : 16 < i.2) (Nat.le_succ _)).mp large
    have zle : DyadicPrimeMass.boundary z ≤ (r.1 : ℝ) := by
      rw [← boundary_quarter]
      exact (boundary_mono l.1).trans bp.2.1
    exact ⟨bp.1, bq.1, (mem_filter.mp tile).2, zle⟩
  have refund := SieveMass.actual_refund (n := n) ha (DyadicPrimeMass.boundary z) (J : ℝ) (Y : ℝ) P
    (fun r => (r.1 : ℝ)+1) (fun r => max 0 ((J : ℝ)-Y-(score r.1+score r.2))) (by
      intro r hr
      obtain ⟨p,q,lt,zr⟩ := good r hr
      exact ⟨p,q,lt,zr,by linarith,le_rfl⟩)
  exact price.trans (mul_le_mul_of_nonneg_left refund Qpos.le)

end OppermannP2.FineD9
