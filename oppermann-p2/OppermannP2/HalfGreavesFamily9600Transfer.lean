import OppermannP2.HalfGreavesFamily9600Data

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open DescriptorCache (descriptors4096 descriptors4096_verified)
open FullExact (PacketMargin packetCount)

attribute [local irreducible] check checkColumn PacketMargin

private theorem atZero {P : ℕ → Prop} {limit c : ℕ}
    (passed : ∀ j : Fin limit, P (0+j.val)) (valid : c < limit) : P c :=
  Eq.mp (congrArg P (Nat.zero_add c)) (passed ⟨c, valid⟩)

theorem row_from_prefix (theta : Theta4) (root : ThetaRoot) (i : Fin 16) {limit : ℕ}
    (passed : CheckedColumns 0 limit) (fit : packetCount (profile4096.row i) ≤ limit)
    (margin : PacketMargin (profile4096.row i) (CachedProfile.cost profile4096 bounds i)) {n : ℕ}
    (score : InFiniteScore (profile4096.row i).lo (profile4096.row i).hi n) : HoldsAt n := by
  have checks (c : ℕ) (hc : c < packetCount (profile4096.row i)) :
      checkColumn profile4096 descriptors4096 bounds c = true := by
    have checked : check c = true := atZero (P:=fun k => check k = true) passed (hc.trans_le fit)
    unfold check at checked
    exact checked
  exact @CachedProfile.row_of_columns theta root 16 profile4096 descriptors4096 descriptors4096_verified
    bounds i checks margin n score

end OppermannP2.HalfGreaves.CachedProfile.Family9600
