import OppermannP2.HalfGreavesFamilyBound

namespace OppermannP2.HalfGreaves.FullExact

open LegendreP2
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open Reduced (Y Z)

/-- The integer fee margin can be passed to the physical transfer without
unfolding the numerical recurrences during elaboration. -/
def PacketMargin (r : Row) (fee : ℕ → ℕ) : Prop :=
  (0:ℤ) < ((baseWord r.lo r.bits*(Y r-256)/Y r : ℕ):ℤ) -
    replayMarkSum (Z r) (Y r) fee - squareWords r.lo r.hi r.bits Grid.Q

theorem row_from_packet_margin (theta : Theta4) (root : ThetaRoot) {bounds : PacketBounds}
    {left right : ℕ} (i : Fin 36) (il : left ≤ i.val) (ir : i.val < right)
    (checked : ∀ c < packetCount (firstFamilyRow i), checkBound bounds (firstFamilyRow i).bits left right c = true)
    (margin : PacketMargin (firstFamilyRow i) (boundCost bounds i))
    {n : ℕ} (row : InFiniteScore (firstFamilyRow i).lo (firstFamilyRow i).hi n) : HoldsAt n :=
  row_from_bounds theta root i il ir checked margin row

end OppermannP2.HalfGreaves.FullExact
