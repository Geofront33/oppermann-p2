import OppermannP2.HalfGreavesRow38Low4
import OppermannP2.HalfGreavesRow38High17

namespace OppermannP2.HalfGreaves.MixedPhysical.Row38

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


open LegendreP2
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open Reduced (Y Z markWord)
open FullExact (PacketMargin packetCount)

theorem base_word : baseWord row.lo row.bits = 592465842256 := by
  rw [Recurrence.baseWord_readout (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem mark_word : replayMarkSum (Z row) (Y row) rowCost = 579324424127 :=
  (markWord rowCost (Z row) (Y row) throughLow1280 throughHigh0).trans (by decide +kernel)

theorem square_word : squareWords row.lo row.hi row.bits Grid.Q = 115786037 := by decide +kernel

theorem net_word : ((592465842256*(Y row-256)/Y row:ℕ):ℤ) - 579324424127 -
    squareWords row.lo row.hi row.bits Grid.Q = 145939869 := by decide +kernel

private def marginWord (B D : ℕ) : Prop :=
  (0:ℤ) < ((B*(Y row-256)/Y row:ℕ):ℤ)-D-squareWords row.lo row.hi row.bits Grid.Q

private theorem arithmetic : marginWord (baseWord row.lo row.bits) (replayMarkSum (Z row) (Y row) rowCost) :=
  Eq.mpr (congrArg₂ marginWord base_word mark_word) (by unfold marginWord; decide +kernel)

attribute [local irreducible] baseWord replayMarkSum squareWords check checkPacket cost PacketMargin

theorem positive : PacketMargin row rowCost := by
  unfold PacketMargin
  exact arithmetic

private theorem atZero {P : ℕ → Prop} {limit j : ℕ}
    (checked : ∀ i : Fin limit, P (0+i.val)) (valid : j < limit) : P j :=
  Eq.mp (congrArg P (Nat.zero_add j)) (checked ⟨j, valid⟩)

private theorem row_checks (passed : CheckedColumns 0 320) (j : ℕ)
    (hj : j < packetCount row) : checkPacket row 1 .eight bounds j = true := by
  have checked : check j = true := atZero (P:=fun i => check i = true) passed hj
  unfold check at checked
  exact checked

theorem from_columns (passed : CheckedColumns 0 320) (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^92-1 ≤ n) (upper : n ≤ 2^93-1) : HoldsAt n := by
  have score := finite_score_in_power_range (lower:=92) (upper:=93)
    (by omega : 2^92 ≤ n+1) (by omega : n+1 ≤ 2^93)
  exact @row_of_packets theta root row valid rfl 1 (by decide) .eight bounds (row_checks passed) positive n score

end OppermannP2.HalfGreaves.MixedPhysical.Row38
