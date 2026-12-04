import OppermannP2.HalfGreavesRow38Totals
import OppermannP2.HalfGreavesMixed128Column320

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow38

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open FullExact (PacketMargin)
open MixedPhysical.Row38 (row bounds positive)

private def index : Fin 6 := ⟨0, by decide⟩

attribute [local irreducible] MixedPhysical.cost

theorem holds (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (score : InFiniteScore row.lo row.hi n) : HoldsAt n := by
  have geometry : Family128.profile.row index = row := rfl
  have word : Family128.bounds index = bounds := rfl
  have margin : PacketMargin (Family128.profile.row index)
      (MixedPhysical.cost (Family128.profile.row index) .eight (Family128.bounds index)) := by
    rw [geometry, word]
    exact positive
  exact Family128.from_columns (i:=index) Family128.through320 (by decide) theta root margin score

theorem holds_between_powers (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^92-1 ≤ n) (upper : n ≤ 2^93-1) : HoldsAt n :=
  holds theta root (finite_score_in_power_range (lower:=92) (upper:=93)
    (by omega) (by omega))

end OppermannP2.HalfGreaves.MixedFamily.MixedRow38
