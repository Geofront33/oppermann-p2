import OppermannP2.HalfGreavesRow37Low4
import OppermannP2.HalfGreavesRow37High17

namespace OppermannP2.HalfGreaves.SubpacketBound.ExactRow37

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


open LegendreP2
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open DescriptorCache (descriptors4096 descriptors4096_verified)
open Row37Pilot (row profile)
open Reduced (Y Z markWord)
open FullExact (PacketMargin packetCount)

theorem base_word : baseWord row.lo row.bits = 592465825051 := by
  rw [Recurrence.baseWord_readout (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem mark_word : replayMarkSum (Z row) (Y row) rowCost = 579278400534 :=
  (markWord rowCost (Z row) (Y row) throughLow1280 throughHigh0).trans (by decide +kernel)

theorem square_word : squareWords row.lo row.hi row.bits Grid.Q = 117123227 := by decide +kernel

theorem net_word : ((592465825051*(Y row-256)/Y row:ℕ):ℤ) - 579278400534 -
    squareWords row.lo row.hi row.bits Grid.Q = 49074365 := by decide +kernel

private def marginWord (B D : ℕ) : Prop :=
  (0:ℤ) < ((B*(Y row-256)/Y row:ℕ):ℤ)-D-squareWords row.lo row.hi row.bits Grid.Q

private theorem arithmetic : marginWord (baseWord row.lo row.bits) (replayMarkSum (Z row) (Y row) rowCost) :=
  Eq.mpr (congrArg₂ marginWord base_word mark_word) (by unfold marginWord; decide +kernel)

attribute [local irreducible] baseWord replayMarkSum squareWords check checkColumn cost PacketMargin

theorem positive : PacketMargin row rowCost := by
  unfold PacketMargin
  exact arithmetic

private theorem atZero {P : ℕ → Prop} {limit c : ℕ}
    (checked : ∀ j : Fin limit, P (0+j.val)) (valid : c < limit) : P c :=
  Eq.mp (congrArg P (Nat.zero_add c)) (checked ⟨c, valid⟩)

private theorem row_checks (passed : CheckedColumns 0 316) (c : ℕ)
    (hc : c < packetCount (profile.row rowIndex)) :
    checkColumn profile descriptors4096 .eight bounds c = true := by
  have checked : check c = true := atZero (P:=fun k => check k = true) passed hc
  unfold check at checked
  exact checked

theorem from_columns (passed : CheckedColumns 0 316) (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^91-1 ≤ n) (upper : n ≤ 2^92-1) : HoldsAt n := by
  have score := finite_score_in_power_range (lower:=91) (upper:=92)
    (by omega : 2^91 ≤ n+1) (by omega : n+1 ≤ 2^92)
  exact @SubpacketBound.row_of_columns theta root 1 profile descriptors4096 descriptors4096_verified
    .eight bounds rowIndex (row_checks passed) positive n score

end OppermannP2.HalfGreaves.SubpacketBound.ExactRow37
