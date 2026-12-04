import OppermannP2.HalfTableSmall
import OppermannP2.Analytic.ExplicitPrimeEstimates

/-! Quarter-bit stages of the physical cofactor table. The wide stages use the
quarter-block reciprocal enclosures proved from the two Chebyshev estimates. -/

namespace OppermannP2.HalfTable
open Finset LegendreP2 LegendreP2.BlockSieve
open DyadicPrimeMass (boundary Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

noncomputable def quarterPrefix (a : ℕ) : Finset ℕ := Nat.primesBelow ⌈boundary a⌉₊

theorem mem_quarterPrefix {a p : ℕ} :
    p ∈ quarterPrefix a ↔ p.Prime ∧ (p : ℝ) < boundary a := by
  rw [quarterPrefix, Nat.mem_primesBelow, Nat.lt_ceil, and_comm]

private theorem boundary_pow (a : ℕ) : (boundary a) ^ 4 = (2 : ℝ) ^ a := by
  rw [DyadicPrimeMass.boundary, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    show (a : ℝ) / 4 * (↑(4 : ℕ) : ℝ) = (a : ℝ) by norm_num, Real.rpow_natCast]

private theorem quarter_score {a p : ℕ} : (p : ℝ) < boundary a ↔ p ^ 4 < 2 ^ a := by
  have hB : 0 ≤ boundary a := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
  have h := pow_lt_pow_iff_left₀ (Nat.cast_nonneg p) hB (by decide : 4 ≠ 0)
  rw [boundary_pow] at h
  exact h.symm.trans (by exact_mod_cast (Iff.rfl : p ^ 4 < 2 ^ a ↔ p ^ 4 < 2 ^ a))

private theorem block_split {a : ℕ} (ha : 4 < a) :
    DyadicPrimeMass.block a (a + 1) = quarterPrefix (a + 1) \ quarterPrefix a := by
  ext p
  rw [DyadicPrimeMass.mem_block ha (Nat.le_succ _), mem_sdiff, mem_quarterPrefix, mem_quarterPrefix]
  constructor
  · rintro ⟨prime, low, high⟩
    exact ⟨⟨prime, high⟩, fun h => low.not_gt h.2⟩
  · rintro ⟨⟨prime, high⟩, prev⟩
    exact ⟨prime, le_of_not_gt (fun low => prev ⟨prime, low⟩), high⟩

private theorem quarterPrefix_mono {a b : ℕ} (hab : a ≤ b) : quarterPrefix a ⊆ quarterPrefix b := by
  intro p hp
  obtain ⟨prime, score⟩ := mem_quarterPrefix.mp hp
  exact mem_quarterPrefix.mpr ⟨prime, quarter_score.mpr
    ((quarter_score.mp score).trans_le (Nat.pow_le_pow_right (by decide) hab))⟩

def wideMass (a : ℕ) : ℕ :=
  Elementary.up scale a + Elementary.up (79 * scale) (a ^ 3) - scale / (2 * a ^ 2)

theorem wideMass_sound (theta : Theta4) (root : ThetaRoot) {a : ℕ} (ha : 88 ≤ a) :
    (scale : ℝ) * ∑ p ∈ DyadicPrimeMass.block a (a + 1), (p : ℝ)⁻¹ ≤ wideMass a := by
  have pos : 0 < a := by omega
  let upper := Elementary.up scale a + Elementary.up (79 * scale) (a ^ 3)
  let lower := scale / (2 * a ^ 2)
  have round (x y : ℕ) (hy : 0 < y) : (x : ℝ) / y ≤ Elementary.up x y := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hy)).mpr
    exact_mod_cast (show x ≤ Elementary.up x y * y from by
      rw [Nat.mul_comm]
      exact (ceilDiv_le_iff_le_mul hy).mp (le_refl (x ⌈/⌉ y)))
  have hLow : (lower : ℝ) ≤ (scale : ℝ) / (2 * (a : ℝ) ^ 2) := by
    have ar : 0 < (a : ℝ) := Nat.cast_pos.mpr pos
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast Nat.div_mul_le_self scale (2 * a ^ 2)
  have hFirst := round scale a pos
  have hSecond := round (79 * scale) (a ^ 3) (by positivity)
  have hMain : (scale : ℝ) * ∑ p ∈ DyadicPrimeMass.block a (a + 1), (p : ℝ)⁻¹ ≤
      (upper : ℝ) - (lower : ℝ) := by
    have estimate := mul_le_mul_of_nonneg_left
      (ExplicitPrimeEstimates.quarter_reciprocal_upper theta root ha) (Nat.cast_nonneg scale)
    simp only [one_div] at estimate
    calc
      _ ≤ _ := estimate
      _ = (scale : ℝ) / a - (scale : ℝ) / (2 * (a : ℝ) ^ 2) + 79 * scale / (a : ℝ) ^ 3 := by ring
      _ ≤ _ := by
        dsimp only [upper]
        push_cast at hSecond ⊢
        linarith only [hLow, hFirst, hSecond]
  change _ ≤ ((upper - lower : ℕ) : ℝ)
  by_cases order : lower ≤ upper
  · rwa [Nat.cast_sub order]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge order), Nat.cast_zero]
    exact hMain.trans (sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_ge order)))

def stepWide (width a : ℕ) (w : PackedTable) : Option PackedTable :=
  if wideMass a < scale then
    some (materialize width (next width (4 * (a + 1)) (wideMass a) none (read w)))
  else none

theorem nextWide_sound_of_charge {offset n left width a charge : ℕ} {t : Table}
    (ha : 88 ≤ a) (mass : (scale:ℝ)*∑ p∈DyadicPrimeMass.block a (a+1),(p:ℝ)⁻¹ ≤ charge)
    (fits : charge < scale) (old : Bounds offset n left width (quarterPrefix a) t) :
    Bounds offset n left width (quarterPrefix (a + 1))
      (next width (4 * (a + 1)) charge none t) := by
  let B := DyadicPrimeMass.block a (a + 1)
  have blockEq : B = quarterPrefix (a + 1) \ quarterPrefix a := block_split (by omega)
  have join : quarterPrefix a ∪ B = quarterPrefix (a + 1) := by
    rw [blockEq]
    exact Finset.union_sdiff_of_subset (quarterPrefix_mono (Nat.le_succ _))
  have br : ∀ p ∈ B, p.Prime := by
    intro p hp
    rw [blockEq] at hp
    exact (mem_quarterPrefix.mp (mem_sdiff.mp hp).1).1
  have scores : ∀ p ∈ B, p ^ 16 ≤ 2 ^ (4 * (a + 1)) := by
    intro p hp
    rw [blockEq] at hp
    have high := quarter_score.mp (mem_quarterPrefix.mp (mem_sdiff.mp hp).1).2
    rw [Nat.mul_comm 4, pow_mul, show p ^ 16 = (p ^ 4) ^ 4 by rw [← pow_mul]]
    exact Nat.pow_le_pow_left high.le 4
  rw [← join]
  exact next_sound (show 0 < 4 * (a + 1) by omega) (B := B) (cap := none)
    (by rw [blockEq]; exact disjoint_sdiff)
    (fun _ hp => (mem_quarterPrefix.mp hp).1) br scores (by simp) mass fits old

theorem nextWide_sound (theta : Theta4) (root : ThetaRoot) {offset n left width a : ℕ} {t : Table}
    (ha : 88 ≤ a) (fits : wideMass a < scale) (old : Bounds offset n left width (quarterPrefix a) t) :
    Bounds offset n left width (quarterPrefix (a + 1))
      (next width (4 * (a + 1)) (wideMass a) none t) :=
  nextWide_sound_of_charge ha (wideMass_sound theta root ha) fits old

theorem stepWide_sound (theta : Theta4) (root : ThetaRoot) {offset n left width a : ℕ} {w r : PackedTable}
    (ha : 88 ≤ a) (old : Bounds offset n left width (quarterPrefix a) (read w))
    (step : stepWide width a w = some r) :
    Bounds offset n left width (quarterPrefix (a + 1)) (read r) := by
  by_cases fits : wideMass a < scale
  · obtain rfl : materialize width (next width (4 * (a + 1)) (wideMass a) none (read w)) = r :=
      by simpa [stepWide, fits] using step
    intro d s hd hs hw
    simpa only [read_materialize width _ _ hw] using nextWide_sound theta root ha fits old d s hd hs hw
  · simp [stepWide, fits] at step

def runWide (width start : ℕ) : ℕ → PackedTable → Option PackedTable
  | 0, w => some w
  | k + 1, w => (runWide width start k w).bind (stepWide width (start + k))

theorem runWide_sound (theta : Theta4) (root : ThetaRoot) {offset n left width start steps : ℕ} {w r : PackedTable}
    (hStart : 88 ≤ start) (old : Bounds offset n left width (quarterPrefix start) (read w))
    (run : runWide width start steps w = some r) :
    Bounds offset n left width (quarterPrefix (start + steps)) (read r) := by
  induction steps generalizing r with
  | zero =>
    obtain rfl : w = r := by simpa [runWide] using run
    simpa using old
  | succ k ih =>
    rw [runWide] at run
    cases previous : runWide width start k w with
    | none => simp [previous] at run
    | some t =>
      simpa only [Nat.add_assoc] using
        stepWide_sound theta root (show 88 ≤ start + k by omega) (ih previous) (by simpa [previous] using run)

theorem smallWide_join : smallPrefix CompletePrimes.limit 352 = quarterPrefix 88 := by
  ext p
  have cutoff : (2 : ℕ) ^ 352 ≤ CompletePrimes.limit ^ 16 := by
    rw [CompletePrimes.limit, ← pow_mul]
  rw [smallPrefix_complete le_rfl cutoff, mem_quarterPrefix, quarter_score]
  apply and_congr_right
  intro _
  rw [show p ^ 16 = (p ^ 4) ^ 4 by rw [← pow_mul], show (2 : ℕ) ^ 352 = (2 ^ 88) ^ 4 by rw [← pow_mul]]
  exact Nat.pow_lt_pow_iff_left (by decide)

def replay (width master steps : ℕ) (first : ℕ := 0) : Option PackedTable :=
  (runSmall width CompletePrimes.limit 56 296
    (materialize width fun b s => HalfWheelShortcut.seedError b master (first + s))).bind
    (runWide width 88 steps)

/-- A computed cofactor table encloses the normalized mass of the actual
Oppermann tent at a quarter-bit cutoff, including both signed lanes. -/
theorem replay_sound (theta : Theta4) (root : ThetaRoot) {n left a master width steps first : ℕ} {r : PackedTable}
    (hn : 2 ^ 48 ≤ n) (hm : a ≤ master) (height : 2 ^ a ≤ ((n + 1) ^ 2 - 1) ^ 4)
    (hWidth : first + width ≤ 2 * master + 49) (hFirst : first ≤ 2 * (master - a) + 16)
    (run : replay width master steps first = some r) :
    Bounds (2 * (master - a) + 16 - first) n left width (quarterPrefix (88 + steps)) (read r) := by
  unfold replay at run
  cases checkpoint : runSmall width CompletePrimes.limit 56 296
      (materialize width fun b s => HalfWheelShortcut.seedError b master (first + s)) with
  | none => simp [checkpoint] at run
  | some w =>
    have base := replaySmall_sound (left := left) hn hm height hWidth hFirst le_rfl
      (by decide : 12 ≤ CompletePrimes.limit) checkpoint
    rw [show (56 : ℕ) + 296 = 352 by decide, smallWide_join] at base
    exact runWide_sound theta root le_rfl base (by simpa [checkpoint] using run)

/-- Read a signed physical lane in the unnormalized units of the three
D9 cofactor sums. -/
theorem cofactor_enclosure {offset n left width z d s : ℕ} {t : Table}
    (hn : 2 ≤ n) (hd : 0 < d) (address : d ^ 16 * 2 ^ offset ≤ 2 ^ s) (hw : s < width)
    (table : Bounds offset n left width (quarterPrefix z) t) :
    let base := (halfRadius n : ℝ) / d * V (quarterPrefix z)
    base * (1 - (t false s : ℝ) / scale) ≤ SieveMass.cofactorMass n left d (boundary z) ∧
      SieveMass.cofactorMass n left d (boundary z) ≤ base * (1 + (t true s : ℝ) / scale) := by
  let P := quarterPrefix z
  let base := (halfRadius n : ℝ) / d * V P
  have hp : ∀ p ∈ P, p.Prime := fun _ h => (mem_quarterPrefix.mp h).1
  have rad : 0 < (halfRadius n : ℝ) := by
    exact_mod_cast (show 0 < halfRadius n by unfold halfRadius; omega)
  have dpos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have vp := V_pos hp
  have basePos : 0 < base := mul_pos (div_pos rad dpos) vp
  have ratio : HalfBlock.T n left d P / V P =
      SieveMass.cofactorMass n left d (boundary z) / base := by
    unfold HalfBlock.T
    rw [show HalfBlock.raw n left d P = SieveMass.cofactorMass n left d (boundary z) from
      HalfBlock.raw_primesBelow n left d (boundary z)]
    dsimp only [base]
    field_simp [dpos.ne', rad.ne', vp.ne']
  obtain ⟨lower, upper⟩ := table d s hd address hw
  change -((t false s : ℝ) / scale) ≤ HalfBlock.T n left d P / V P - 1 at lower
  change HalfBlock.T n left d P / V P - 1 ≤ (t true s : ℝ) / scale at upper
  rw [ratio] at lower upper
  constructor
  · rw [mul_comm]
    exact (le_div_iff₀ basePos).mp (by linarith only [lower])
  · rw [mul_comm]
    exact (div_le_iff₀ basePos).mp (by linarith only [upper])

end OppermannP2.HalfTable
