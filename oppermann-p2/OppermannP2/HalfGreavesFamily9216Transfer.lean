import OppermannP2.HalfGreavesFamily9216Margin18
import OppermannP2.HalfGreavesFamilyBoundMargin

namespace OppermannP2.HalfGreaves.FullExact.Family9216

open LegendreP2
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open Reduced (Y Z)

set_option Elab.async false
set_option maxRecDepth 8192

attribute [local irreducible] checkBound baseWord replayMarkSum squareWords boundCost PacketMargin

private theorem atZero {P : ℕ → Prop} {limit c : ℕ}
    (proof : ∀ j : Fin limit, P (0+j.val)) (valid : c < limit) : P c :=
  Eq.mp (congrArg P (Nat.zero_add c)) (proof ⟨c, valid⟩)

theorem at_column {limit c : ℕ} (checked : CheckedColumns 0 limit) (valid : c < limit) :
    checkBound bounds 10 17 20 c = true :=
  atZero (P:=fun j => checkBound bounds 10 17 20 j = true) checked valid

private abbrev i18 : Fin 36 := ⟨17,by decide⟩

private theorem check18 (passed : CheckedColumns 0 248) (c : ℕ)
    (valid : c < packetCount (firstFamilyRow i18)) :
    checkBound bounds (firstFamilyRow i18).bits 17 20 c = true := by
  change checkBound bounds 10 17 20 c = true
  exact at_column passed valid

private theorem margin18 : PacketMargin R18.row R18.rowCost := by
  unfold PacketMargin
  exact R18.positive

private theorem row18_score (passed : CheckedColumns 0 248) (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (score : InFiniteScore (firstFamilyRow i18).lo (firstFamilyRow i18).hi n) : HoldsAt n := by
  have lower : 17 ≤ i18.val := by decide
  have upper : i18.val < 20 := by decide
  exact @row_from_packet_margin theta root bounds 17 20 i18 lower upper (check18 passed) margin18 n score

theorem row18_of_columns (passed : CheckedColumns 0 248) (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^72-1 ≤ n) (upper : n ≤ 2^73-1) : HoldsAt n := by
  have score := finite_score_in_power_range (lower:=72) (upper:=73) (by omega : 2^72 ≤ n+1)
    (by omega : n+1 ≤ 2^73)
  exact row18_score passed theta root score

end OppermannP2.HalfGreaves.FullExact.Family9216
