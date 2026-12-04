import OppermannP2.Analytic.AdaptiveWords
import LegendreP2.SimdWords

/-! Exact lane arithmetic for packed adaptive error rows. The existing
160-bit lanes allow a checked directed product without materializing a
separate natural-number array for each predecessor. -/

namespace OppermannP2.AdaptivePackedArithmetic

open LegendreP2.FiniteSieve.SimdWords

private theorem same_upper_bounds {a b : ℕ} (h : ∀ k : ℕ, a ≤ k ↔ b ≤ k) : a = b :=
  le_antisymm ((h b).mpr le_rfl) ((h a).mp le_rfl)

private theorem divide_twice (x : ℕ) : (x ⌈/⌉ 2^43) ⌈/⌉ 32 = x ⌈/⌉ 2^48 := by
  apply same_upper_bounds
  intro k
  rw [ceilDiv_le_iff_le_mul (by decide : (0:ℕ)<32),
    ceilDiv_le_iff_le_mul (by decide : (0:ℕ)<2^43),
    ceilDiv_le_iff_le_mul (by decide : (0:ℕ)<2^48),
    ← Nat.mul_assoc, show (2:ℕ)^43*32=2^48 by decide]

private theorem divide_thirty_two (x : ℕ) : (x*2^38) ⌈/⌉ 2^43 = x ⌈/⌉ 32 := by
  apply same_upper_bounds
  intro k
  rw [ceilDiv_le_iff_le_mul (by decide : (0:ℕ)<2^43),
    ceilDiv_le_iff_le_mul (by decide : (0:ℕ)<32),
    Nat.mul_comm x, show (2:ℕ)^43=2^38*32 by decide, Nat.mul_assoc]
  exact Nat.mul_le_mul_left_iff (by decide : (0:ℕ)<2^38)

private theorem digit_mulDiv {K a c w i : ℕ} (good : checkedMulDiv K a c true = some w)
    (hi : i < K) : digit w i = (digit a i*c) ⌈/⌉ (2^43) := by
  have h := checkedMulDiv_get good hi
  rw [Nat.ceilDiv_eq_add_pred_div, Nat.add_sub_assoc (by decide : (1:ℕ)≤2^43)]
  simpa only [ite_true] using h

/-- Divide each product by 2^48 with outward rounding. Division by
2^43 followed by division by 32 has the same result in every lane. -/
def mulWord (K row c : ℕ) : Option ℕ := do
  let first ← checkedMulDiv K row c true
  checkedMulDiv K first (2^38) true

theorem mulWord_get {K row c out i : ℕ} (checked : mulWord K row c = some out)
    (hi : i < K) : digit out i = AdaptiveWords.mulWord (digit row i) c := by
  unfold mulWord at checked
  obtain ⟨middle, first, second⟩ := Option.bind_eq_some_iff.mp checked
  rw [digit_mulDiv second hi, digit_mulDiv first hi, divide_thirty_two, divide_twice]
  rfl

/-- Move predecessor lanes to higher levels and discard levels outside
the finite row. A legal order only reads lanes above its shift. -/
def raise (K shift row : ℕ) : ℕ := mix K (radix^shift*row) 0

theorem raise_get {K shift row i : ℕ} (hi : i < K) (inside : shift ≤ i) :
    digit (raise K shift row) i = digit row (i-shift) := by
  rw [raise, mix_get, ite_eq_left hi, digit_div, digit_div,
    ← pow_mul_pow_sub radix inside, Nat.mul_div_mul_left _ _ (Nat.pow_pos (by decide : 0 < radix))]

end OppermannP2.AdaptivePackedArithmetic
