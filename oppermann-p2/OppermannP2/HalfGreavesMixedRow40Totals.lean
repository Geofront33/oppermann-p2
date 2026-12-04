import OppermannP2.HalfGreavesMixedRow40Low4
import OppermannP2.HalfGreavesMixedRow40High5

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow40

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


open LegendreP2
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open Reduced (Y Z markWord)
open FullExact (PacketMargin packetCount)

theorem base_word : baseWord row.lo row.bits = 592465865038 := by
  rw [Recurrence.baseWord_readout (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem mark_word : replayMarkSum (Z row) (Y row) rowCost = 579589690799 :=
  (markWord rowCost (Z row) (Y row) throughLow1280 throughHigh0).trans (by decide +kernel)

theorem square_word : squareWords row.lo row.hi row.bits Grid.Q = 113323899 := by decide +kernel

theorem net_word : ((592465865038*(Y row-256)/Y row:ℕ):ℤ) - 579589690799 -
    squareWords row.lo row.hi row.bits Grid.Q = 157193637 := by decide +kernel

private def marginWord (B D : ℕ) : Prop :=
  (0:ℤ) < ((B*(Y row-256)/Y row:ℕ):ℤ)-D-squareWords row.lo row.hi row.bits Grid.Q

private theorem arithmetic : marginWord (baseWord row.lo row.bits) (replayMarkSum (Z row) (Y row) rowCost) :=
  Eq.mpr (congrArg₂ marginWord base_word mark_word) (by unfold marginWord; decide +kernel)

attribute [local irreducible] baseWord replayMarkSum squareWords PacketMargin

theorem positive : PacketMargin row rowCost := by
  unfold PacketMargin
  exact arithmetic

end OppermannP2.HalfGreaves.MixedFamily.MixedRow40
