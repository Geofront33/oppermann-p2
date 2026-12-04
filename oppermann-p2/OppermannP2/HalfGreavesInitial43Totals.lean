import OppermannP2.HalfGreavesInitial43Low6
import OppermannP2.HalfGreavesInitial43High5

namespace OppermannP2.HalfGreaves.Reduced.Initial43

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


open LegendreP2
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

theorem base_word : baseWord row.lo row.bits = 784757069828 := by
  rw [Recurrence.baseWord_readout (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem mark_word : replayMarkSum (Z row) (Y row) rowCost = 713761264770 :=
  (markWord rowCost (Z row) (Y row) throughLow1664 throughHigh0).trans (by decide +kernel)

theorem square_word : squareWords row.lo row.hi row.bits Grid.Q = 10801695237 := by decide +kernel

theorem net_word :
    ((784757069828*(Y row-256)/Y row:ℕ):ℤ) - 713761264770 -
      squareWords row.lo row.hi row.bits Grid.Q = 23693780991 := by decide +kernel

private def marginWord (B D : ℕ) : Prop :=
  (0:ℤ) < ((B*(Y row-256)/Y row:ℕ):ℤ)-D-squareWords row.lo row.hi row.bits Grid.Q

private theorem positive : marginWord (baseWord row.lo row.bits) (replayMarkSum (Z row) (Y row) rowCost) :=
  Eq.mpr (congrArg₂ marginWord base_word mark_word) (by unfold marginWord; decide +kernel)

/-- Both open Oppermann halves in the original integer parameter. -/
theorem explicit (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^43-1 ≤ n) (upper : n ≤ 2^44-1) : HoldsAt n := by
  have lower' : 2^43 ≤ n+1 := by omega
  have upper' : n+1 ≤ 2^44 := by omega
  refine witness_low valid theta root ?_ packetState packetTrace positive
  constructor
  · change 2^(43*128) ≤ (n+1)^128
    rw [pow_mul]
    exact Nat.pow_le_pow_left lower' 128
  · change (n+1)^128 ≤ 2^(44*128)
    rw [pow_mul]
    exact Nat.pow_le_pow_left upper' 128

end OppermannP2.HalfGreaves.Reduced.Initial43
