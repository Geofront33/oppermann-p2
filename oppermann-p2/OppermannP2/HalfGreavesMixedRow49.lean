import OppermannP2.HalfGreavesMixedRow49Totals
import OppermannP2.HalfGreavesMixed64Column352

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow49

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open FullExact (PacketMargin)

private def index : Fin 8 := ⟨5, by decide⟩

attribute [local irreducible] MixedPhysical.cost

theorem holds (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (score : InFiniteScore row.lo row.hi n) : HoldsAt n := by
  have geometry : Family64.profile.row index = row := rfl
  have word : Family64.bounds index = bounds := rfl
  have margin : PacketMargin (Family64.profile.row index)
      (MixedPhysical.cost (Family64.profile.row index) .eight (Family64.bounds index)) := by
    rw [geometry, word]
    exact positive
  exact Family64.from_columns (i:=index) Family64.through352 (by decide) theta root margin score

end OppermannP2.HalfGreaves.MixedFamily.MixedRow49
