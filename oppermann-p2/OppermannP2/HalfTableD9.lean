import OppermannP2.HalfTableWide

/-! Use the physical cofactor lanes in the D9 rough term, direct prime
marks, and physical pair credits. -/

namespace OppermannP2.HalfTable
open Finset LegendreP2 LegendreP2.BlockSieve SievePointwise
open DyadicPrimeMass (boundary)

noncomputable def halfTableVolume (n z : ℕ) : ℝ :=
  (halfRadius n : ℝ) * V (quarterPrefix z)

private theorem halfTableVolume_nonneg (n z : ℕ) : 0 ≤ halfTableVolume n z := by
  unfold halfTableVolume
  exact mul_nonneg (Nat.cast_nonneg _) (V_pos (fun _ hp => (mem_quarterPrefix.mp hp).1)).le

private theorem fixedPointPos : 0 < (scale : ℝ) := by norm_num [scale]

/-- The integer rough numerator, clipped at zero, bounds the actual rough
half-tent mass at modulus one. -/
theorem rough_word_sound {offset n left width z s : ℕ} {t : Table}
    (hn : 2 ≤ n) (address : offset ≤ s) (hw : s < width)
    (table : Bounds offset n left width (quarterPrefix z) t) :
    ((scale - t false s : ℕ) : ℝ) * halfTableVolume n z ≤
      (scale : ℝ) * SieveMass.cofactorMass n left 1 (boundary z) := by
  by_cases he : t false s ≤ scale
  · have addr : (1 : ℕ) ^ 16 * 2 ^ offset ≤ 2 ^ s := by
      simpa only [one_pow, one_mul] using (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) address)
    have lower := (cofactor_enclosure hn (by decide : 0 < (1 : ℕ)) addr hw table).1
    simp only [Nat.cast_one, div_one] at lower
    rw [Nat.cast_sub he]
    calc
      _ = (scale : ℝ) * (halfTableVolume n z * (1 - (t false s : ℝ) / scale)) := by
        field_simp [fixedPointPos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left lower fixedPointPos.le
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge he), Nat.cast_zero, zero_mul]
    exact mul_nonneg fixedPointPos.le (SieveMass.cofactorMass_nonneg ..)

/-- One direct-mark block can use a common upper lane and a single bound
on its weighted reciprocal sum. -/
theorem marked_block_sound {offset n left width z s : ℕ} {t : Table}
    (hn : 2 ≤ n) (hw : s < width) (table : Bounds offset n left width (quarterPrefix z) t)
    (B : Finset ℕ) (Y majorant : ℝ)
    (addresses : ∀ p ∈ B, 0 < p ∧ p ^ 16 * 2 ^ offset ≤ 2 ^ s)
    (mass : (∑ p ∈ B, max 0 (Y - score p) / (p : ℝ)) ≤ majorant) :
    (∑ p ∈ B, max 0 (Y - score p) * SieveMass.cofactorMass n left p (boundary z)) ≤
      halfTableVolume n z * (1 + (t true s : ℝ) / scale) * majorant := by
  let factor := halfTableVolume n z * (1 + (t true s : ℝ) / scale)
  have nonneg : 0 ≤ factor := mul_nonneg (halfTableVolume_nonneg n z)
    (add_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) fixedPointPos.le))
  calc
    _ ≤ ∑ p ∈ B, factor * (max 0 (Y - score p) / (p : ℝ)) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨pPos, address⟩ := addresses p hp
      have upper := (cofactor_enclosure hn pPos address hw table).2
      refine (mul_le_mul_of_nonneg_left upper (le_max_left _ _)).trans_eq ?_
      dsimp only [factor, halfTableVolume]
      ring
    _ = factor * (∑ p ∈ B, max 0 (Y - score p) / (p : ℝ)) := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left mass nonneg

/-- A common lower lane bounds the physical credit for each admissibly
addressed pair. The supplied weights are the individual nonnegative
D9 credits before normalization. -/
theorem refund_block_sound {offset n left width z s : ℕ} {t : Table}
    (hn : 2 ≤ n) (hw : s < width) (table : Bounds offset n left width (quarterPrefix z) t)
    (pairs : Finset (ℕ × ℕ)) (credit : ℕ × ℕ → ℝ)
    (addresses : ∀ r ∈ pairs, 0 < r.1 * r.2 ∧ (r.1 * r.2) ^ 16 * 2 ^ offset ≤ 2 ^ s)
    (hCredit : ∀ r ∈ pairs, 0 ≤ credit r) :
    halfTableVolume n z * (1 - (t false s : ℝ) / scale) *
        (∑ r ∈ pairs, credit r / ((r.1 * r.2 : ℕ) : ℝ)) ≤
      ∑ r ∈ pairs, credit r * SieveMass.cofactorMass n left (r.1 * r.2) (boundary z) := by
  rw [mul_sum]
  apply sum_le_sum
  intro r hr
  obtain ⟨pos, address⟩ := addresses r hr
  have lower := (cofactor_enclosure hn pos address hw table).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left lower (hCredit r hr))
  unfold halfTableVolume
  exact Eq.le (by ring)

end OppermannP2.HalfTable
