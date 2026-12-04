import OppermannP2.HalfGreavesSecondLow6
import OppermannP2.HalfGreavesSecondHigh8

/-! The second genuine Greaves row, whose exact hard base is read from
the same archived state as the first. -/

namespace OppermannP2.HalfGreaves.Reduced.Second

open LegendreP2
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

theorem base_word : baseWord row.lo row.bits = 785092472281 := by
  rw [Recurrence.baseWord_readout (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem mark_word : replayMarkSum (Z row) (Y row) secondCost = 754056295380 :=
  (markWord secondCost (Z row) (Y row) throughLow1664 throughHigh0).trans (by decide +kernel)

theorem square_word : squareWords row.lo row.hi row.bits Grid.Q = 1966751666 := by decide +kernel

private def marginWord (B D : ℕ) : Prop :=
  (0:ℤ) < ((B*(Y row-256)/Y row:ℕ):ℤ)-D-squareWords row.lo row.hi row.bits Grid.Q

theorem net_word :
    ((785092472281*(Y row-256)/Y row:ℕ):ℤ) - 754056295380 -
      squareWords row.lo row.hi row.bits Grid.Q = 1030408367 := by decide +kernel

private theorem positive : marginWord (baseWord row.lo row.bits) (replayMarkSum (Z row) (Y row) secondCost) :=
  Eq.mpr (congrArg₂ marginWord base_word mark_word) (by unfold marginWord; decide +kernel)

/-- Both open Oppermann halves for every integer in the second row. -/
theorem second_row (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (height : InFiniteScore row.lo row.hi n) : HoldsAt n :=
  witness valid theta root height packetState packetTrace positive

theorem second_explicit (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^56-1 ≤ n) (upper : n ≤ 2^57-1) : HoldsAt n := by
  have lower' : 2^56 ≤ n+1 := by omega
  have upper' : n+1 ≤ 2^57 := by omega
  refine second_row theta root ⟨?_, ?_⟩
  · change 2^(56*128) ≤ (n+1)^128
    rw [pow_mul]
    exact Nat.pow_le_pow_left lower' 128
  · change (n+1)^128 ≤ 2^(57*128)
    rw [pow_mul]
    exact Nat.pow_le_pow_left upper' 128

end OppermannP2.HalfGreaves.Reduced.Second
