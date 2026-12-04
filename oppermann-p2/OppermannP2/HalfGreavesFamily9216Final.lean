import OppermannP2.HalfGreavesFamily9216First
import OppermannP2.HalfGreavesFamily9216Column256
import OppermannP2.HalfGreavesFamily9216Margin19
import OppermannP2.HalfGreavesFamily9216Margin20

namespace OppermannP2.HalfGreaves.FullExact.Family9216

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

set_option Elab.async false
set_option maxRecDepth 8192

attribute [local irreducible] checkBound baseWord replayMarkSum squareWords boundCost PacketMargin

private theorem at_row {i : Fin 36} (bits : (firstFamilyRow i).bits = 10)
    (fit : packetCount (firstFamilyRow i) ≤ 256) (c : ℕ) (valid : c < packetCount (firstFamilyRow i)) :
    checkBound bounds (firstFamilyRow i).bits 17 20 c = true :=
  Eq.mpr (congrArg (fun b => checkBound bounds b 17 20 c = true) bits)
    (at_column through256 (valid.trans_le fit))

private abbrev i19 : Fin 36 := ⟨18,by decide⟩
private abbrev i20 : Fin 36 := ⟨19,by decide⟩

private theorem margin19 : PacketMargin R19.row R19.rowCost := by
  unfold PacketMargin
  exact R19.positive

private theorem margin20 : PacketMargin R20.row R20.rowCost := by
  unfold PacketMargin
  exact R20.positive

private theorem row19_score (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (score : InFiniteScore (firstFamilyRow i19).lo (firstFamilyRow i19).hi n) : HoldsAt n := by
  have lower : 17 ≤ i19.val := by decide
  have upper : i19.val < 20 := by decide
  have fit : packetCount (firstFamilyRow i19) ≤ 256 := by decide
  exact @row_from_packet_margin theta root bounds 17 20 i19 lower upper (at_row rfl fit) margin19 n score

private theorem row20_score (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (score : InFiniteScore (firstFamilyRow i20).lo (firstFamilyRow i20).hi n) : HoldsAt n := by
  have lower : 17 ≤ i20.val := by decide
  have upper : i20.val < 20 := by decide
  have fit : packetCount (firstFamilyRow i20) ≤ 256 := by decide
  exact @row_from_packet_margin theta root bounds 17 20 i20 lower upper (at_row rfl fit) margin20 n score

theorem row19 (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^73-1 ≤ n) (upper : n ≤ 2^74-1) : HoldsAt n := by
  have score := finite_score_in_power_range (lower:=73) (upper:=74) (by omega : 2^73 ≤ n+1)
    (by omega : n+1 ≤ 2^74)
  exact row19_score theta root score

theorem row20 (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^74-1 ≤ n) (upper : n ≤ 2^75-1) : HoldsAt n := by
  have score := finite_score_in_power_range (lower:=74) (upper:=75) (by omega : 2^74 ≤ n+1)
    (by omega : n+1 ≤ 2^75)
  exact row20_score theta root score

end OppermannP2.HalfGreaves.FullExact.Family9216
