import OppermannP2.FineD9Pairs

namespace OppermannP2.FineD9

open Finset LegendreP2 SievePointwise
open HalfTable (Table Bounds scale halfTableVolume quarterPrefix)
open DyadicPrimeMass (Theta4 boundary)
open ExplicitPrimeEstimates (ThetaRoot)

private theorem block_log {a b p : ℕ} (ha : 16 < a) (hab : a ≤ b)
    (right : b ≤ (a/16+1)*16) (hp : p ∈ FinePrimeMass.block a b) : Nat.log 2 p = a/16 := by
  obtain ⟨_, lo, hi⟩ := (FinePrimeMass.mem_block ha hab).mp hp
  have lower : (2 : ℝ)^(a/16 : ℕ) ≤ FinePrimeMass.boundary a := by
    rw [← Real.rpow_natCast, FinePrimeMass.boundary]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h : ((a/16*16 : ℕ):ℝ) ≤ a := by exact_mod_cast Nat.div_mul_le_self a 16
    push_cast at h
    linarith only [h]
  have upper : FinePrimeMass.boundary b ≤ (2 : ℝ)^((a/16+1 : ℕ)) := by
    rw [← Real.rpow_natCast, FinePrimeMass.boundary]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h : (b:ℝ) ≤ ((a/16+1)*16 : ℕ) := by exact_mod_cast right
    push_cast at h ⊢
    linarith only [h]
  exact Nat.log_eq_of_pow_le_of_lt_pow (by exact_mod_cast lower.trans lo)
    (by exact_mod_cast hi.trans_le upper)

private theorem bin_log {a p : ℕ} (ha : 16 < a) (hp : p ∈ bin a) : Nat.log 2 p = a/16 :=
  block_log ha (Nat.le_succ _) (by omega) hp

def primePairBit (r : ℕ×ℕ) : ℕ×ℕ := (Nat.log 2 r.1, Nat.log 2 r.2)

def pairTileBit (i : ℕ×ℕ) : ℕ×ℕ := (i.1/16, i.2/16)

def physicalBitTiles (width offset z J Y top : ℕ) (bit : ℕ×ℕ) : Finset (ℕ×ℕ) :=
  (physicalTiles width offset z J Y top).filter (fun i => pairTileBit i = bit)

def physicalBitWord (width offset z J Y top : ℕ) (bit : ℕ×ℕ) (t : ℕ → Table) : ℕ :=
  ∑ i ∈ physicalBitTiles width offset z J Y top bit,
    pairCreditWord (t (pairCutoff i.1)) offset z J Y i.1 i.2

noncomputable def quarterPairs (a b : ℕ) : Finset (ℕ×ℕ) := rangePairs 4 (4*a) (4*b)

def quarterPairAddress (offset a b : ℕ) : ℕ := offset + 4*((a+1)+(b+1))

def quarterMassLowerWord (a : ℕ) : ℕ :=
  (max 0 (((scale/a : ℕ) : ℤ) - Elementary.up scale (2*a^2) -
    Elementary.up (650*scale) ((69*a/400)^5))).toNat

/-- The original quarter-bit physical invoice in `physical_refunds`, with
zero credit when the lower cofactor lane is at least `scale`. -/
def quarterPairCreditWord (t : Table) (offset z J Y a b : ℕ) : ℕ :=
  let right := quarterMassLowerWord b - (if a = b then Elementary.up scale (2^(a/4)) else 0)
  let gap := J-Y-((a+1)+(b+1))
  let ratio := 27^4
  (quarterMassLowerWord a * right * (scale - t false (quarterPairAddress offset a b)) * z * ratio * gap) /
    (scale^2 * (a+1) * (ratio+11) * Y * (if a=b then 2 else 1))

private theorem quarterCutoff_eq (a : ℕ) : rangePairCutoff 4 (4*a) = a+1 := by
  unfold rangePairCutoff
  omega

private theorem quarterAddress_eq (offset a b : ℕ) :
    rangePairAddress 4 offset (4*a) (4*b) = quarterPairAddress offset a b := by
  unfold rangePairAddress quarterPairAddress
  omega

private theorem quarter_credit_eq (t : Table) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (offset z J Y : ℕ) :
    rangePairCreditWord t 4 offset z J Y (4*a) (4*b) = quarterPairCreditWord t offset z J Y a b := by
  have mass (p : ℕ) (hp : 0 < p) : rangeMassLowerWord 4 (4*p) = quarterMassLowerWord p := by
    unfold rangeMassLowerWord quarterMassLowerWord
    rw [show 4*p+4 = 4*(p+1) by omega, FinePrimeMass.massLower_quarter _ hp]
  have eq : 4*a = 4*b ↔ a=b := by omega
  have bit : 4*a/16 = a/4 := by omega
  have gap : 4*(J-Y)-((4*a+4)+(4*b+4)) = 4*(J-Y-((a+1)+(b+1))) := by omega
  simp only [rangePairCreditWord, quarterPairCreditWord, quarterCutoff_eq, quarterAddress_eq,
    mass a ha, mass b hb, eq, maxReciprocalWord, bit, gap]
  let f := quarterMassLowerWord a *
    (quarterMassLowerWord b - (if a=b then Elementary.up scale (2^(a/4)) else 0)) *
    (scale - t false (quarterPairAddress offset a b)) * z * 27^4
  let g := J-Y-((a+1)+(b+1))
  let D := scale^2*(a+1)*(27^4+11)
  let e : ℕ := if a=b then 2 else 1
  change f*(4*g)/(D*4*Y*e) = (f*g)/(D*Y*e)
  rw [show f*(4*g)=4*(f*g) by ring, show D*4*Y*e=4*(D*Y*e) by ring,
    Nat.mul_div_mul_left _ _ (by decide : 0 < 4)]

theorem quarterPairCreditWord_sound_of_ratio (theta : Theta4) (ratio : QuarterVolumeRatio)
    {n left width offset z J Y a b : ℕ} {t : Table} (hn : 2 ≤ n) (hz : 160 ≤ z)
    (start : z ≤ a) (order : a ≤ b) (ypos : 0 < Y) (jy : Y ≤ J)
    (live : quarterPairAddress offset a b < width)
    (table : Bounds offset n left width (quarterPrefix (a+1)) t) :
    (quarterPairCreditWord t offset z J Y a b : ℝ)*Y*halfTableVolume n z ≤
      (scale : ℝ) * ∑ r ∈ quarterPairs a b, SieveMass.pairRefundMass n left J Y r := by
  have bound := rangePairCreditWord_sound_of_ratio (a := 4*a) (b := 4*b) (d := 4) theta ratio hn hz
    (by omega) (by decide) (by decide) (by omega) ypos jy
    (by rwa [quarterAddress_eq]) (by rwa [quarterCutoff_eq])
  rw [quarter_credit_eq t (by omega) (by omega)] at bound
  exact bound

theorem quarterPairCreditWord_sound (theta : Theta4) (root : ThetaRoot)
    {n left width offset z J Y a b : ℕ} {t : Table} (hn : 2 ≤ n) (hz : 160 ≤ z)
    (start : z ≤ a) (order : a ≤ b) (ypos : 0 < Y) (jy : Y ≤ J)
    (live : quarterPairAddress offset a b < width)
    (table : Bounds offset n left width (quarterPrefix (a+1)) t) :
    (quarterPairCreditWord t offset z J Y a b : ℝ)*Y*halfTableVolume n z ≤
      (scale : ℝ) * ∑ r ∈ quarterPairs a b, SieveMass.pairRefundMass n left J Y r :=
  quarterPairCreditWord_sound_of_ratio theta (quarterVolumeRatio_of_root theta root) hn hz start order ypos jy live table

def quarterBitTiles (width offset z J Y top : ℕ) (bit : ℕ×ℕ) : Finset (ℕ×ℕ) :=
  (Ico (max z (4*bit.1)) (min top (4*(bit.1+1))) ×ˢ
    Ico (max z (4*bit.2)) (min (J-Y) (4*(bit.2+1)))).filter (fun i =>
      i.1 ≤ i.2 ∧ quarterPairAddress offset i.1 i.2 < width ∧ (i.1+1)+(i.2+1) < J-Y)

def quarterBitWord (width offset z J Y top : ℕ) (bit : ℕ×ℕ) (t : ℕ → Table) : ℕ :=
  ∑ i ∈ quarterBitTiles width offset z J Y top bit,
    quarterPairCreditWord (t (i.1+1)) offset z J Y i.1 i.2

private theorem quarter_block_unique {p a b : ℕ}
    (ha : p ∈ FinePrimeMass.block (4*a) (4*a+4))
    (hb : p ∈ FinePrimeMass.block (4*b) (4*b+4)) : a=b := by
  have pa := mem_Ioc.mp (mem_filter.mp ha).1
  have pb := mem_Ioc.mp (mem_filter.mp hb).1
  apply le_antisymm
  · by_contra! lt
    exact (not_lt_of_ge (pb.2.trans (Nat.floor_mono (boundary_mono (by omega : 4*b+4 ≤ 4*a))))) pa.1
  · by_contra! lt
    exact (not_lt_of_ge (pa.2.trans (Nat.floor_mono (boundary_mono (by omega : 4*a+4 ≤ 4*b))))) pb.1

private theorem quarter_tiles_disjoint (tiles : Finset (ℕ×ℕ)) :
    Set.PairwiseDisjoint (↑tiles : Set (ℕ×ℕ)) (fun i => quarterPairs i.1 i.2) := by
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro r ri rj
  obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp ri).1
  obtain ⟨c,d⟩ := mem_product.mp (mem_filter.mp rj).1
  exact ne (Prod.ext (quarter_block_unique a c) (quarter_block_unique b d))

/-- All original quarter-bit tiles in one binary prime box, counted once. -/
theorem quarterBitWord_sound_of_ratio (theta : Theta4) (ratio : QuarterVolumeRatio)
    {n left width offset z J Y top : ℕ} (hn : 2 ≤ n) (hz : 160 ≤ z)
    (ypos : 0 < Y) (jy : Y ≤ J) (bit : ℕ×ℕ) (P : Finset (ℕ×ℕ)) (t : ℕ → Table)
    (table : ∀ i ∈ quarterBitTiles width offset z J Y top bit,
      Bounds offset n left width (quarterPrefix (i.1+1)) (t (i.1+1)))
    (included : ∀ i ∈ quarterBitTiles width offset z J Y top bit, quarterPairs i.1 i.2 ⊆ P) :
    (quarterBitWord width offset z J Y top bit t : ℝ)*Y*halfTableVolume n z ≤
      (scale : ℝ) * ∑ r ∈ P with primePairBit r = bit, SieveMass.pairRefundMass n left J Y r := by
  let tiles := quarterBitTiles width offset z J Y top bit
  have relation (i : ℕ×ℕ) (hi : i ∈ tiles) : z ≤ i.1 ∧ i.1 ≤ i.2 ∧
      quarterPairAddress offset i.1 i.2 < width ∧ i.1/4=bit.1 ∧ i.2/4=bit.2 := by
    obtain ⟨hprod, order, live, _⟩ := mem_filter.mp hi
    obtain ⟨p,q⟩ := mem_product.mp hprod
    obtain ⟨a,b⟩ := mem_Ico.mp p
    obtain ⟨c,d⟩ := mem_Ico.mp q
    exact ⟨by omega, order, live, by omega, by omega⟩
  have sub : tiles.biUnion (fun i => quarterPairs i.1 i.2) ⊆ P.filter (fun r => primePairBit r = bit) := by
    intro r hr
    obtain ⟨i, hi, hr⟩ := mem_biUnion.mp hr
    obtain ⟨zle, order, _, first, second⟩ := relation i hi
    obtain ⟨p,q⟩ := mem_product.mp (mem_filter.mp hr).1
    have lp := block_log (by omega : 16 < 4*i.1) (by omega : 4*i.1 ≤ 4*i.1+4) (by omega) p
    have lq := block_log (by omega : 16 < 4*i.2) (by omega : 4*i.2 ≤ 4*i.2+4) (by omega) q
    exact mem_filter.mpr ⟨included i hi hr, Prod.ext (show Nat.log 2 r.1 = bit.1 by omega)
      (show Nat.log 2 r.2 = bit.2 by omega)⟩
  have lower : (quarterBitWord width offset z J Y top bit t : ℝ)*Y*halfTableVolume n z ≤
      (scale : ℝ)*∑ r ∈ tiles.biUnion (fun i => quarterPairs i.1 i.2), SieveMass.pairRefundMass n left J Y r := by
    unfold quarterBitWord
    change ((∑ i ∈ tiles, quarterPairCreditWord (t (i.1+1)) offset z J Y i.1 i.2 : ℕ) : ℝ)*Y*
      halfTableVolume n z ≤ _
    rw [Nat.cast_sum, sum_mul, sum_mul, sum_biUnion (quarter_tiles_disjoint tiles), mul_sum]
    apply sum_le_sum
    intro i hi
    obtain ⟨start, order, live, _, _⟩ := relation i hi
    exact quarterPairCreditWord_sound_of_ratio theta ratio hn hz start order ypos jy live (table i hi)
  exact lower.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub (fun r _ _ =>
    mul_nonneg (le_max_left _ _) (SieveMass.cofactorMass_nonneg ..))) (Nat.cast_nonneg _))

theorem quarterBitWord_sound (theta : Theta4) (root : ThetaRoot)
    {n left width offset z J Y top : ℕ} (hn : 2 ≤ n) (hz : 160 ≤ z)
    (ypos : 0 < Y) (jy : Y ≤ J) (bit : ℕ×ℕ) (P : Finset (ℕ×ℕ)) (t : ℕ → Table)
    (table : ∀ i ∈ quarterBitTiles width offset z J Y top bit,
      Bounds offset n left width (quarterPrefix (i.1+1)) (t (i.1+1)))
    (included : ∀ i ∈ quarterBitTiles width offset z J Y top bit, quarterPairs i.1 i.2 ⊆ P) :
    (quarterBitWord width offset z J Y top bit t : ℝ)*Y*halfTableVolume n z ≤
      (scale : ℝ) * ∑ r ∈ P with primePairBit r = bit, SieveMass.pairRefundMass n left J Y r :=
  quarterBitWord_sound_of_ratio theta (quarterVolumeRatio_of_root theta root) hn hz ypos jy bit P t table included

/-- The physical tiles provide the archived per-bit-pair lower word.
The pair set may include further admissible pairs used by other estimates. -/
theorem physicalBitWord_sound_of_ratio (theta : Theta4) (ratio : QuarterVolumeRatio)
    {n left width offset z J Y top : ℕ} (hn : 2 ≤ n) (hz : 160 ≤ z)
    (ypos : 0 < Y) (jy : Y ≤ J) (bit : ℕ×ℕ) (P : Finset (ℕ×ℕ)) (t : ℕ → Table)
    (table : ∀ i ∈ physicalBitTiles width offset z J Y top bit,
      Bounds offset n left width (quarterPrefix (pairCutoff i.1)) (t (pairCutoff i.1)))
    (included : ∀ i ∈ physicalBitTiles width offset z J Y top bit, pairs i.1 i.2 ⊆ P) :
    (physicalBitWord width offset z J Y top bit t : ℝ) * Y * halfTableVolume n z ≤
      (scale : ℝ) * ∑ r ∈ P with primePairBit r = bit, SieveMass.pairRefundMass n left J Y r := by
  let tiles := physicalBitTiles width offset z J Y top bit
  have relation (i : ℕ×ℕ) (hi : i ∈ tiles) :
      4*z ≤ i.1 ∧ i.1 ≤ i.2 ∧ pairAddress offset i.1 i.2 < width := by
    have h := mem_filter.mp (mem_filter.mp hi).1
    exact ⟨(mem_Ico.mp (mem_product.mp h.1).1).1, h.2.1, h.2.2.1⟩
  have sub : tiles.biUnion (fun i => pairs i.1 i.2) ⊆ P.filter (fun r => primePairBit r = bit) := by
    intro r hr
    obtain ⟨i, hi, hr⟩ := mem_biUnion.mp hr
    have lower := relation i hi
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hr).1
    exact mem_filter.mpr ⟨included i hi hr,
      (Prod.ext (bin_log (by omega) a) (bin_log (by omega) b)).trans (mem_filter.mp hi).2⟩
  exact (pairTileSum_sound_of_ratio theta ratio hn hz ypos jy tiles t relation table).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub (fun r _ _ =>
      mul_nonneg (le_max_left _ _) (SieveMass.cofactorMass_nonneg ..))) (Nat.cast_nonneg _))

theorem physicalBitWord_sound (theta : Theta4) (root : ThetaRoot)
    {n left width offset z J Y top : ℕ} (hn : 2 ≤ n) (hz : 160 ≤ z)
    (ypos : 0 < Y) (jy : Y ≤ J) (bit : ℕ×ℕ) (P : Finset (ℕ×ℕ)) (t : ℕ → Table)
    (table : ∀ i ∈ physicalBitTiles width offset z J Y top bit,
      Bounds offset n left width (quarterPrefix (pairCutoff i.1)) (t (pairCutoff i.1)))
    (included : ∀ i ∈ physicalBitTiles width offset z J Y top bit, pairs i.1 i.2 ⊆ P) :
    (physicalBitWord width offset z J Y top bit t : ℝ) * Y * halfTableVolume n z ≤
      (scale : ℝ) * ∑ r ∈ P with primePairBit r = bit, SieveMass.pairRefundMass n left J Y r :=
  physicalBitWord_sound_of_ratio theta (quarterVolumeRatio_of_root theta root) hn hz ypos jy bit P t table included

/-- Take the greatest of the coarse, fine and analytic pair prices in each
common pair of binary prime bits, then add each box once. -/
theorem pairBoxMax_sound_of_ratio (theta : Theta4) (ratio : QuarterVolumeRatio)
    {n left width offset z J Y top : ℕ} (hn : 2 ≤ n) (ha : 1 ≤ left) (hz : 160 ≤ z)
    (ypos : 0 < Y) (jy : Y ≤ J) (boxes P : Finset (ℕ×ℕ)) (t : ℕ → Table)
    (inside : ∀ r ∈ P, primePairBit r ∈ boxes)
    (good : ∀ r ∈ P, r.1.Prime ∧ r.2.Prime ∧ r.1 < r.2 ∧ boundary z ≤ r.1)
    (table : ∀ bit ∈ boxes, ∀ i ∈ physicalBitTiles width offset z J Y top bit,
      Bounds offset n left width (quarterPrefix (pairCutoff i.1)) (t (pairCutoff i.1)))
    (included : ∀ bit ∈ boxes, ∀ i ∈ physicalBitTiles width offset z J Y top bit, pairs i.1 i.2 ⊆ P)
    (quarterTable : ∀ bit ∈ boxes, ∀ i ∈ quarterBitTiles width offset z J Y top bit,
      Bounds offset n left width (quarterPrefix (i.1+1)) (t (i.1+1)))
    (quarterIncluded : ∀ bit ∈ boxes, ∀ i ∈ quarterBitTiles width offset z J Y top bit,
      quarterPairs i.1 i.2 ⊆ P)
    (analytic : (ℕ×ℕ) → ℕ)
    (analyticSound : ∀ bit ∈ boxes, (analytic bit : ℝ)*Y*halfTableVolume n z ≤
      (scale : ℝ) * ∑ r ∈ P with primePairBit r = bit, SieveMass.pairRefundMass n left J Y r) :
    ((∑ bit ∈ boxes, max (max (quarterBitWord width offset z J Y top bit t)
      (physicalBitWord width offset z J Y top bit t)) (analytic bit) : ℕ) : ℝ) * Y * halfTableVolume n z ≤ (scale : ℝ) *
      ∑ m ∈ halfSupport n left (boundary z), halfTent n left m * refund J Y m := by
  let credit (bit : ℕ×ℕ) := max (max (quarterBitWord width offset z J Y top bit t)
    (physicalBitWord width offset z J Y top bit t)) (analytic bit)
  have volume : 0 ≤ halfTableVolume n z := by
    unfold halfTableVolume
    exact mul_nonneg (Nat.cast_nonneg _) (BlockSieve.V_pos (fun _ hp => (HalfTable.mem_quarterPrefix.mp hp).1)).le
  have each (bit : ℕ×ℕ) (hb : bit ∈ boxes) : (credit bit : ℝ)*Y*halfTableVolume n z ≤
      (scale : ℝ) * ∑ r ∈ P with primePairBit r = bit, SieveMass.pairRefundMass n left J Y r := by
    have physical := physicalBitWord_sound_of_ratio theta ratio hn hz ypos jy bit P t (table bit hb) (included bit hb)
    have quarter := quarterBitWord_sound_of_ratio theta ratio hn hz ypos jy bit P t (quarterTable bit hb) (quarterIncluded bit hb)
    dsimp only [credit]
    rw [Nat.cast_max, Nat.cast_max, max_mul_of_nonneg _ _ (Nat.cast_nonneg Y),
      max_mul_of_nonneg _ _ (Nat.cast_nonneg Y), max_mul_of_nonneg _ _ volume, max_mul_of_nonneg _ _ volume]
    exact max_le (max_le quarter physical) (analyticSound bit hb)
  change ((∑ bit ∈ boxes, credit bit : ℕ) : ℝ)*Y*halfTableVolume n z ≤ _
  rw [Nat.cast_sum, sum_mul, sum_mul]
  have combined := sum_le_sum each
  rw [← mul_sum, sum_fiberwise_of_maps_to inside] at combined
  refine combined.trans (mul_le_mul_of_nonneg_left (SieveMass.actual_refund ha (boundary z) J Y P
    (fun r => (r.1 : ℝ)+1) (fun r => max 0 ((J : ℝ)-Y-(score r.1+score r.2))) ?_) (Nat.cast_nonneg _))
  intro r hr
  obtain ⟨p,q,lt,cut⟩ := good r hr
  exact ⟨p,q,lt,cut,by linarith,le_rfl⟩

theorem pairBoxMax_sound (theta : Theta4) (root : ThetaRoot)
    {n left width offset z J Y top : ℕ} (hn : 2 ≤ n) (ha : 1 ≤ left) (hz : 160 ≤ z)
    (ypos : 0 < Y) (jy : Y ≤ J) (boxes P : Finset (ℕ×ℕ)) (t : ℕ → Table)
    (inside : ∀ r ∈ P, primePairBit r ∈ boxes)
    (good : ∀ r ∈ P, r.1.Prime ∧ r.2.Prime ∧ r.1 < r.2 ∧ boundary z ≤ r.1)
    (table : ∀ bit ∈ boxes, ∀ i ∈ physicalBitTiles width offset z J Y top bit,
      Bounds offset n left width (quarterPrefix (pairCutoff i.1)) (t (pairCutoff i.1)))
    (included : ∀ bit ∈ boxes, ∀ i ∈ physicalBitTiles width offset z J Y top bit, pairs i.1 i.2 ⊆ P)
    (quarterTable : ∀ bit ∈ boxes, ∀ i ∈ quarterBitTiles width offset z J Y top bit,
      Bounds offset n left width (quarterPrefix (i.1+1)) (t (i.1+1)))
    (quarterIncluded : ∀ bit ∈ boxes, ∀ i ∈ quarterBitTiles width offset z J Y top bit,
      quarterPairs i.1 i.2 ⊆ P)
    (analytic : (ℕ×ℕ) → ℕ)
    (analyticSound : ∀ bit ∈ boxes, (analytic bit : ℝ)*Y*halfTableVolume n z ≤
      (scale : ℝ) * ∑ r ∈ P with primePairBit r = bit, SieveMass.pairRefundMass n left J Y r) :
    ((∑ bit ∈ boxes, max (max (quarterBitWord width offset z J Y top bit t)
      (physicalBitWord width offset z J Y top bit t)) (analytic bit) : ℕ) : ℝ) * Y * halfTableVolume n z ≤ (scale : ℝ) *
      ∑ m ∈ halfSupport n left (boundary z), halfTent n left m * refund J Y m :=
  pairBoxMax_sound_of_ratio theta (quarterVolumeRatio_of_root theta root) hn ha hz ypos jy boxes P t inside good
    table included quarterTable quarterIncluded analytic analyticSound

end OppermannP2.FineD9
