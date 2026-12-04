import OppermannP2.HalfTableD9
import OppermannP2.Analytic.PrimeMass

/-! Sixteenth-bit physical D9 rows. The lower index of a cell is used as its
Lean index, so the archived upper addresses are obtained by adding one. -/

namespace OppermannP2.FineD9

open Finset Real LegendreP2
open LegendreP2.DyadicPrimeMass (Theta4)
open OppermannP2.HalfTable OppermannP2.SievePointwise
open ExplicitPrimeEstimates (ThetaRoot)

noncomputable def bin (a : ℕ) : Finset ℕ := FinePrimeMass.block a (a + 1)

theorem boundary_mono : Monotone FinePrimeMass.boundary := by
  intro a b hab
  unfold FinePrimeMass.boundary
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  gcongr

theorem boundary_quarter (a : ℕ) :
    FinePrimeMass.boundary (4 * a) = DyadicPrimeMass.boundary a := by
  unfold FinePrimeMass.boundary DyadicPrimeMass.boundary
  push_cast
  congr 1
  ring

private theorem logTwoPos : 0 < log (2 : ℝ) := log_pos (by norm_num)

private theorem score_lt_boundary {p a : ℕ} (hp : 0 < p) :
    score p < (a : ℝ) / 4 ↔ (p : ℝ) < FinePrimeMass.boundary a := by
  have pos : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have bpos : 0 < FinePrimeMass.boundary a := rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  rw [← log_lt_log_iff pos bpos, FinePrimeMass.boundary_log, score, Real.logb]
  constructor
  · intro h
    have w := (div_lt_iff₀ logTwoPos).mp
      (show log p / log 2 < (a : ℝ) / 16 by linarith only [h])
    exact w
  · intro h
    have w := (div_lt_iff₀ logTwoPos).mpr h
    linarith only [w]

theorem block_pow {a b p : ℕ} (ha : 16 < a) (hab : a ≤ b) (hp : p ∈ FinePrimeMass.block a b) :
    0 < p ∧ p ^ 16 ≤ 2 ^ b := by
  obtain ⟨pr, _, hh⟩ := (FinePrimeMass.mem_block ha hab).mp hp
  refine ⟨pr.pos, ?_⟩
  have h := pow_lt_pow_left₀ hh (Nat.cast_nonneg p) (by decide : 16 ≠ 0)
  unfold FinePrimeMass.boundary at h
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    show ((b : ℝ) / 16) * (16 : ℕ) = b by ring,
    Real.rpow_natCast] at h
  exact (show p ^ 16 < 2 ^ b by exact_mod_cast h).le

theorem bin_pow {a p : ℕ} (ha : 16 < a) (hp : p ∈ bin a) :
    0 < p ∧ p ^ 16 ≤ 2 ^ (a + 1) :=
  block_pow ha (Nat.le_succ _) hp

theorem block_score {a b p : ℕ} (ha : 16 < a) (hab : a ≤ b) (hp : p ∈ FinePrimeMass.block a b) :
    score p ≤ (b : ℝ) / 4 := by
  obtain ⟨pr, _, high⟩ := (FinePrimeMass.mem_block ha hab).mp hp
  exact ((score_lt_boundary pr.pos).mpr high).le

theorem bin_score {a p : ℕ} (ha : 16 < a) (hp : p ∈ bin a) :
    score p ≤ (↑(a + 1) : ℝ) / 4 :=
  block_score ha (Nat.le_succ _) hp

private theorem volume_nonneg (n z : ℕ) : 0 ≤ halfTableVolume n z := by
  unfold halfTableVolume
  exact mul_nonneg (Nat.cast_nonneg _) (BlockSieve.V_pos (fun _ hp => (mem_quarterPrefix.mp hp).1)).le

private theorem unit_pos : 0 < (scale : ℝ) := by norm_num [scale]

private theorem product_round (a b : ℕ) :
    (a : ℝ) * (b : ℝ) / scale ≤ (roundProduct a b : ℝ) := by
  apply (div_le_iff₀ unit_pos).mpr
  exact_mod_cast ((ceilDiv_le_iff_le_mul (by decide : 0 < scale)).mp
    (le_refl (a*b ⌈/⌉ scale))).trans_eq (Nat.mul_comm ..)

private theorem offset_pow {p s offset : ℕ} (h : p ^ 16 ≤ 2 ^ s) :
    p ^ 16 * 2 ^ offset ≤ 2 ^ (offset + s) := by
  rw [Nat.add_comm offset, pow_add]
  exact Nat.mul_le_mul_right _ h

/-- The same upper word used by the archive for one marked sixteenth-bit
cell. The term with the subtracted floor is included in `weightedUpper`. -/
def markedRangeWord (t : Table) (offset a b Y : ℕ) : ℕ :=
  roundProduct (FinePrimeMass.weightedUpper scale a b (4 * Y)) (scale + t true (offset + b))

def markedWord (t : Table) (offset a Y : ℕ) : ℕ := markedRangeWord t offset a (a+1) Y

theorem markedRangeWord_sound (theta : Theta4) {n left width offset z a b Y : ℕ} {t : Table}
    (hn : 2 ≤ n) (minLog : 26 ≤ 69 * a / 1600)
    (hab : a < b) (span : b ≤ a+16) (hy : b ≤ 4 * Y) (live : offset + b < width)
    (table : Bounds offset n left width (quarterPrefix z) t) :
    (scale : ℝ) * ∑ p ∈ FinePrimeMass.block a b, max 0 ((Y : ℝ) - score p) *
        SieveMass.cofactorMass n left p (DyadicPrimeMass.boundary z) ≤
      (markedRangeWord t offset a b Y : ℝ) * Y * halfTableVolume n z := by
  have ha : 16 < a := by omega
  let s := offset + b
  let m := FinePrimeMass.weightedUpper scale a b (4 * Y)
  let P := FinePrimeMass.block a b
  have yp : 0 < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have memScore : ∀ p ∈ P, score p ≤ Y := by
    intro p hp
    obtain ⟨pr, _, high⟩ := (FinePrimeMass.mem_block ha hab.le).mp hp
    have q := (score_lt_boundary pr.pos).mpr high
    have h : (b : ℝ) ≤ 4 * Y := by exact_mod_cast hy
    linarith only [q,h]
  have weighted := FinePrimeMass.rounded_mark_block_score theta (by decide : 0 < scale) hab span minLog hy
  change (scale : ℝ) * (∑ p ∈ P, (1 - score p / Y) / p) ≤ (m : ℝ) at weighted
  have factor (p : ℕ) (hp : p ∈ P) :
      max 0 ((Y : ℝ) - score p) / (p : ℝ) = (Y : ℝ) * ((1 - score p / Y) / p) := by
    rw [max_eq_right (sub_nonneg.mpr (memScore p hp))]
    field_simp [yp.ne', (Nat.cast_pos.mpr (block_pow ha hab.le hp).1 : (0 : ℝ) < p).ne']
  have hMass : (∑ p ∈ P, (1 - score p / Y) / p) ≤ (m : ℝ) / scale :=
    (le_div_iff₀ unit_pos).mpr (by simpa only [mul_comm] using weighted)
  have mass : (∑ p ∈ P, max 0 ((Y : ℝ) - score p) / (p : ℝ)) ≤ (Y : ℝ) * (m / (scale : ℝ)) := by
    calc
      _ = ∑ p ∈ P, (Y : ℝ) * ((1 - score p / Y) / p) := sum_congr rfl factor
      _ = _ := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hMass yp.le
  have price := marked_block_sound hn live table P Y (Y * (m / (scale : ℝ)))
    (fun p hp => ⟨(block_pow ha hab.le hp).1, offset_pow (offset := offset) (block_pow ha hab.le hp).2⟩) mass
  have r := product_round m (scale + t true s)
  rw [Nat.cast_add] at r
  have non : 0 ≤ (Y : ℝ) * halfTableVolume n z := mul_nonneg yp.le (volume_nonneg n z)
  calc
    _ ≤ (scale : ℝ) * (halfTableVolume n z * (1 + (t true s : ℝ) / scale) *
        (Y * (m / (scale : ℝ)))) := mul_le_mul_of_nonneg_left price unit_pos.le
    _ = ((m : ℝ) * ((scale : ℝ) + t true s) / scale) * ((Y : ℝ) * halfTableVolume n z) := by
      field_simp [unit_pos.ne']
    _ ≤ _ := by
      change _ ≤ (roundProduct m (scale + t true s) : ℝ) * Y * halfTableVolume n z
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right r non

theorem markedWord_sound (theta : Theta4) {n left width offset z a Y : ℕ} {t : Table}
    (hn : 2 ≤ n) (minLog : 26 ≤ 69 * a / 1600)
    (hy : a + 1 ≤ 4 * Y) (live : offset + (a + 1) < width)
    (table : Bounds offset n left width (quarterPrefix z) t) :
    (scale : ℝ) * ∑ p ∈ bin a, max 0 ((Y : ℝ) - score p) *
        SieveMass.cofactorMass n left p (DyadicPrimeMass.boundary z) ≤
      (markedWord t offset a Y : ℝ) * Y * halfTableVolume n z :=
  markedRangeWord_sound theta hn minLog (by omega) (by omega) hy live table

private theorem block_split (lo b : ℕ) (hlo : lo ≤ b) :
    FinePrimeMass.block lo (b + 1) = FinePrimeMass.block lo b ∪ bin b := by
  have orders : ⌊FinePrimeMass.boundary lo⌋₊ ≤ ⌊FinePrimeMass.boundary b⌋₊ ∧
      ⌊FinePrimeMass.boundary b⌋₊ ≤ ⌊FinePrimeMass.boundary (b + 1)⌋₊ :=
    ⟨Nat.floor_mono (boundary_mono hlo), Nat.floor_mono (boundary_mono (Nat.le_succ _))⟩
  ext p
  simp only [bin, FinePrimeMass.block, mem_filter, mem_Ioc, mem_union]
  rcases orders with ⟨loB, bHi⟩
  constructor
  · rintro ⟨⟨low, high⟩, pr⟩
    by_cases le : p ≤ ⌊FinePrimeMass.boundary b⌋₊
    · exact Or.inl ⟨⟨low,le⟩,pr⟩
    · exact Or.inr ⟨⟨lt_of_not_ge le,high⟩,pr⟩
  · rintro (⟨⟨low, high⟩, pr⟩ | ⟨⟨low, high⟩, pr⟩)
    · exact ⟨⟨low,high.trans bHi⟩,pr⟩
    · exact ⟨⟨loB.trans_lt low,high⟩,pr⟩

private theorem block_disjoint (lo b : ℕ) : Disjoint (FinePrimeMass.block lo b) (bin b) := by
  apply disjoint_left.mpr
  intro p h₁ h₂
  unfold bin FinePrimeMass.block at *
  have hi := (mem_Ioc.mp (mem_filter.mp h₁).1).2
  exact (not_lt_of_ge hi) (mem_Ioc.mp (mem_filter.mp h₂).1).1

theorem sum_over_bins (lo hi : ℕ) (hlo : lo ≤ hi) (f : ℕ → ℝ) :
    (∑ p ∈ FinePrimeMass.block lo hi, f p) =
      ∑ a ∈ Ico lo hi, ∑ p ∈ bin a, f p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlo
  induction k with
  | zero => simp [FinePrimeMass.block]
  | succ k ih =>
    have base : lo ≤ lo + k := by omega
    rw [Nat.add_succ, block_split lo (lo+k) base, sum_union (block_disjoint lo (lo+k)),
      sum_Ico_succ_top base, ih base]

private theorem marked_coverage {n left z Y : ℕ} (hz : 160 ≤ z) (hzy : z ≤ Y) :
    (∑ p ∈ SieveMass.marks n left (DyadicPrimeMass.boundary z),
        max 0 ((Y : ℝ) - score p) * SieveMass.cofactorMass n left p (DyadicPrimeMass.boundary z)) ≤
    (∑ p ∈ FinePrimeMass.block (4 * z) (4 * Y),
        max 0 ((Y : ℝ) - score p) * SieveMass.cofactorMass n left p (DyadicPrimeMass.boundary z)) := by
  classical
  let P := SieveMass.marks n left (DyadicPrimeMass.boundary z)
  let B := FinePrimeMass.block (4*z) (4*Y)
  let f := fun p => max 0 ((Y : ℝ) - score p) * SieveMass.cofactorMass n left p (DyadicPrimeMass.boundary z)
  have clear (p : ℕ) (hp : p ∈ P) (notB : p ∉ B) : f p = 0 := by
    have hm := (mem_filter.mp hp)
    have h : ¬ score p < (Y : ℝ) := by
      intro less
      apply notB
      refine (FinePrimeMass.mem_block (by omega : 16 < 4*z) (by omega : 4*z ≤ 4*Y)).mpr
        ⟨hm.2.1, ?_, ?_⟩
      · rw [boundary_quarter]
        exact hm.2.2
      · apply (score_lt_boundary hm.2.1.pos).mp
        push_cast
        linarith only [less]
    unfold f
    rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt h)), zero_mul]
  have same : (∑ p ∈ P ∩ B, f p) = ∑ p ∈ P, f p :=
    sum_subset inter_subset_left (fun p hp np => clear p hp (fun hb => np (mem_inter.mpr ⟨hp,hb⟩)))
  rw [← same]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun p _ _ => mul_nonneg (le_max_left _ _) (SieveMass.cofactorMass_nonneg ..))

/-- Price any consecutive group of fine bins. This permits comparing the
direct price with the analytic ledger on the same prime block. -/
theorem markedBlock_sound (theta : Theta4) {n left width offset z Y lo hi : ℕ} {t : Table}
    (hn : 2 ≤ n) (lower : 640 ≤ lo) (hlo : lo ≤ hi) (upper : hi ≤ 4 * Y)
    (live : offset + hi < width)
    (table : Bounds offset n left width (quarterPrefix z) t) :
    (scale : ℝ) * ∑ p ∈ FinePrimeMass.block lo hi,
      max 0 ((Y : ℝ) - score p) * SieveMass.cofactorMass n left p (DyadicPrimeMass.boundary z) ≤
    ((∑ a ∈ Ico lo hi, markedWord t offset a Y : ℕ) : ℝ) * Y * halfTableVolume n z := by
  rw [sum_over_bins lo hi hlo, mul_sum, Nat.cast_sum, sum_mul, sum_mul]
  apply sum_le_sum
  intro a ha
  obtain ⟨al, au⟩ := mem_Ico.mp ha
  have loglo : 26 ≤ 69*a/1600 := by omega
  exact markedWord_sound theta hn loglo (by omega) (by omega) table

/-- Sum fine physical prices to bound the entire marked mass in a half.
Primes at or beyond the weight cutoff contribute zero. -/
theorem markedWords_sound (theta : Theta4) {n left width offset z Y : ℕ} {t : Table}
    (hn : 2 ≤ n) (hz : 160 ≤ z) (hzy : z ≤ Y)
    (live : offset + 4 * Y < width)
    (table : Bounds offset n left width (quarterPrefix z) t) :
    (scale : ℝ) * ∑ p ∈ SieveMass.marks n left (DyadicPrimeMass.boundary z),
      max 0 ((Y : ℝ) - score p) * SieveMass.cofactorMass n left p (DyadicPrimeMass.boundary z) ≤
    ((∑ a ∈ Ico (4*z) (4*Y), markedWord t offset a Y : ℕ) : ℝ) * Y * halfTableVolume n z := by
  exact (mul_le_mul_of_nonneg_left (marked_coverage hz hzy) unit_pos.le).trans
    (markedBlock_sound theta hn (by omega) (by omega) le_rfl live table)

/-- The part of binary prime bit `i` between the sieve and weight cutoffs,
in sixteenth-bit coordinates. -/
def markedBitLo (z i : ℕ) : ℕ := max (4*z) (16*i)

def markedBitHi (Y i : ℕ) : ℕ := min (4*Y) (16*(i+1))

/-- Within one quarter-bit block, retain the smaller of its whole-block
price and the sum of its four sixteenth-bit prices. -/
def markedQuarterWord (t : Table) (offset Y q : ℕ) : ℕ :=
  min (markedRangeWord t offset (4*q) (4*(q+1)) Y)
    (∑ a ∈ Ico (4*q) (4*(q+1)), markedWord t offset a Y)

def markedBitWords (t : Table) (offset z Y i : ℕ) : ℕ :=
  ∑ q ∈ Ico (max z (4*i)) (min Y (4*(i+1))), markedQuarterWord t offset Y q

private theorem markedQuarterWord_sound (theta : Theta4) {n left width offset z Y q : ℕ} {t : Table}
    (hn : 2 ≤ n) (hq : 160 ≤ q) (hqY : q < Y) (live : offset + 4*Y < width)
    (table : Bounds offset n left width (quarterPrefix z) t) :
    (scale : ℝ) * ∑ p ∈ FinePrimeMass.block (4*q) (4*(q+1)),
      max 0 ((Y : ℝ) - score p) * SieveMass.cofactorMass n left p (DyadicPrimeMass.boundary z) ≤
      (markedQuarterWord t offset Y q : ℝ) * Y * halfTableVolume n z := by
  have coarse := markedRangeWord_sound theta hn (by omega : 26 ≤ 69*(4*q)/1600)
    (by omega : 4*q < 4*(q+1)) (by omega) (by omega : 4*(q+1) ≤ 4*Y) (by omega) table
  have fine := markedBlock_sound theta hn (by omega : 640 ≤ 4*q)
    (by omega : 4*q ≤ 4*(q+1)) (by omega : 4*(q+1) ≤ 4*Y) (by omega) table
  unfold markedQuarterWord
  rw [Nat.cast_min]
  rcases le_total (markedRangeWord t offset (4*q) (4*(q+1)) Y)
      (∑ a ∈ Ico (4*q) (4*(q+1)), markedWord t offset a Y) with h | h
  · rw [min_eq_left (by exact_mod_cast h)]
    exact coarse
  · rw [min_eq_right (by exact_mod_cast h)]
    exact fine

private theorem markedBit_bounds {z Y i : ℕ} (hzy : z < Y)
    (hi : i ∈ Icc (z/4) ((Y-1)/4)) : markedBitLo z i ≤ markedBitHi Y i := by
  obtain ⟨a,b⟩ := mem_Icc.mp hi
  simp only [markedBitLo, markedBitHi, max_le_iff, le_min_iff]
  omega

private theorem markedBit_fiber (z Y i : ℕ) :
    (Ico (4*z) (4*Y)).filter (fun a => a/16 = i) = Ico (markedBitLo z i) (markedBitHi Y i) := by
  ext a
  simp only [mem_filter, mem_Ico, markedBitLo, markedBitHi, max_le_iff, lt_min_iff]
  omega

private theorem sum_over_quarters (lo hi : ℕ) (hlo : lo ≤ hi) (f : ℕ → ℝ) :
    (∑ p ∈ FinePrimeMass.block (4*lo) (4*hi), f p) =
      ∑ q ∈ Ico lo hi, ∑ p ∈ FinePrimeMass.block (4*q) (4*(q+1)), f p := by
  rw [sum_over_bins _ _ (by omega)]
  have mapsto : ∀ a ∈ Ico (4*lo) (4*hi), a/4 ∈ Ico lo hi := by
    intro a ha
    obtain ⟨l,h⟩ := mem_Ico.mp ha
    exact mem_Ico.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to mapsto (fun a => ∑ p ∈ bin a, f p)]
  apply sum_congr rfl
  intro q hq
  obtain ⟨l,h⟩ := mem_Ico.mp hq
  rw [sum_over_bins _ _ (by omega)]
  congr 1
  ext a
  simp only [mem_filter, mem_Ico]
  omega

theorem markedBitWords_sound (theta : Theta4) {n left width offset z Y i : ℕ} {t : Table}
    (hn : 2 ≤ n) (hz : 160 ≤ z) (hzy : z < Y) (hi : i ∈ Icc (z/4) ((Y-1)/4))
    (live : offset + 4*Y < width) (table : Bounds offset n left width (quarterPrefix z) t) :
    (scale : ℝ) * ∑ p ∈ FinePrimeMass.block (markedBitLo z i) (markedBitHi Y i),
      max 0 ((Y : ℝ) - score p) * SieveMass.cofactorMass n left p (DyadicPrimeMass.boundary z) ≤
      (markedBitWords t offset z Y i : ℝ) * Y * halfTableVolume n z := by
  have loEq : markedBitLo z i = 4 * max z (4*i) := by
    unfold markedBitLo
    omega
  have hiEq : markedBitHi Y i = 4 * min Y (4*(i+1)) := by
    unfold markedBitHi
    omega
  have ordered := markedBit_bounds hzy hi
  rw [loEq, hiEq] at ordered ⊢
  rw [sum_over_quarters _ _ (by omega), mul_sum, markedBitWords, Nat.cast_sum, sum_mul, sum_mul]
  apply sum_le_sum
  intro q hq
  obtain ⟨l,h⟩ := mem_Ico.mp hq
  exact markedQuarterWord_sound theta hn (by omega) (by omega) live table

/-- On each binary prime bit, use the cheaper of the physical upper price
and a proved analytic upper price on the same clipped block. -/
theorem markedBitMin_sound (theta : Theta4) {n left width offset z Y : ℕ} {t : Table}
    (hn : 2 ≤ n) (hz : 160 ≤ z) (hzy : z < Y)
    (live : offset + 4*Y < width) (table : Bounds offset n left width (quarterPrefix z) t)
    (analytic : ℕ → ℕ)
    (upper : ∀ i ∈ Icc (z/4) ((Y-1)/4),
      (scale : ℝ) * ∑ p ∈ FinePrimeMass.block (markedBitLo z i) (markedBitHi Y i),
        max 0 ((Y : ℝ) - score p) * SieveMass.cofactorMass n left p (DyadicPrimeMass.boundary z) ≤
        (analytic i : ℝ) * Y * halfTableVolume n z) :
    (scale : ℝ) * ∑ m ∈ halfSupport n left (DyadicPrimeMass.boundary z), halfTent n left m * debit Y m ≤
    ((∑ i ∈ Icc (z/4) ((Y-1)/4), min (analytic i) (markedBitWords t offset z Y i) : ℕ) : ℝ) *
      Y * halfTableVolume n z := by
  rw [SieveMass.actual_debit]
  apply (mul_le_mul_of_nonneg_left (marked_coverage hz hzy.le) unit_pos.le).trans
  let f (p : ℕ) := max 0 ((Y : ℝ) - score p) *
    SieveMass.cofactorMass n left p (DyadicPrimeMass.boundary z)
  change (scale : ℝ) * (∑ p ∈ FinePrimeMass.block (4*z) (4*Y), f p) ≤ _
  have groups : (∑ p ∈ FinePrimeMass.block (4*z) (4*Y), f p) =
      ∑ i ∈ Icc (z/4) ((Y-1)/4),
        ∑ p ∈ FinePrimeMass.block (markedBitLo z i) (markedBitHi Y i), f p := by
    rw [sum_over_bins _ _ (by omega)]
    have mapsto : ∀ a ∈ Ico (4*z) (4*Y), a/16 ∈ Icc (z/4) ((Y-1)/4) := by
      intro a ha
      obtain ⟨lo,hi⟩ := mem_Ico.mp ha
      exact mem_Icc.mpr (by omega)
    rw [← sum_fiberwise_of_maps_to mapsto (fun a => ∑ p ∈ bin a, f p)]
    apply sum_congr rfl
    intro i hi
    rw [markedBit_fiber, sum_over_bins _ _ (markedBit_bounds hzy hi)]
  rw [groups, mul_sum, Nat.cast_sum, sum_mul, sum_mul]
  apply sum_le_sum
  intro i hi
  rcases le_total (analytic i) (markedBitWords t offset z Y i) with small | small
  · simpa only [min_eq_left small, f] using upper i hi
  · simpa only [min_eq_right small, f] using markedBitWords_sound theta hn hz hzy hi live table

end OppermannP2.FineD9
