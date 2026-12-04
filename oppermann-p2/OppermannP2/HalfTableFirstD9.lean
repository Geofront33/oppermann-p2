import OppermannP2.HalfTablePackedTrace
import OppermannP2.HalfTableD9

/-! Physical cofactor checkpoint for the first deficit cell, with quarter
height 1956 and prime cutoff score 190. -/

namespace OppermannP2.HalfTable.Packed.FirstD9
open LegendreP2.DyadicPrimeMass (Theta4 boundary)
open ExplicitPrimeEstimates (ThetaRoot)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 10000000 in
checkPackedD3% 3945, 7344, 10792, 102, 16

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem readout :
    read output false 0 = 7783479719 ∧ read output true 0 = 7704545532 ∧
    read output false 760 = 102030278691 ∧ read output true 760 = 103907478400 := by
  decide +kernel

/-- The replayed lower lane bounds the actual rough half-interval
mass in the first D9 cell. The two wide-bin Chebyshev inputs remain explicit. -/
theorem rough (theta : Theta4) (root : ThetaRoot) {n left : ℕ}
    (height : 2 ^ 1956 ≤ ((n + 1) ^ 2 - 1) ^ 4) :
    (8788309542489 : ℝ) * halfTableVolume n 190 ≤
      (scale : ℝ) * SieveMass.cofactorMass n left 1 (boundary 190) := by
  have hn : 2 ^ 48 ≤ n := by
    by_contra! lt
    have pn : n + 1 ≤ (2 : ℕ) ^ 48 := by omega
    have h' : ((n + 1) ^ 2 - 1) ^ 4 ≤ (2 : ℕ) ^ 384 := by
      rw [show 384 = 48 * 2 * 4 by decide, pow_mul, pow_mul]
      exact Nat.pow_le_pow_left ((Nat.sub_le ..).trans (Nat.pow_le_pow_left pn 2)) 4
    exact ((Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) (by decide : 384 < 1956)).not_ge)
      (height.trans h')
  have table : Bounds 0 n left 3945 (quarterPrefix 190) (read output) :=
    replay_sound theta root hn (by decide) height (by decide) (by decide) replay_checked
  have base := rough_word_sound (s := 0) ((by decide : 2 ≤ (2 : ℕ) ^ 48).trans hn)
    (by decide : 0 ≤ 0) (by decide : 0 < 3945) table
  rw [readout.1, show (scale - 7783479719 : ℕ) = 8788309542489 by decide] at base
  exact base

end OppermannP2.HalfTable.Packed.FirstD9
