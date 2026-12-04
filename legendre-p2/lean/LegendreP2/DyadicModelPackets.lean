module

public import LegendreP2.RosserSmallPackets
public import LegendreP2.DyadicBankPackets
public import LegendreP2.DyadicRosserSchedule

@[expose] public section

namespace LegendreP2.DyadicRosserSchedule
open Finset BlockSieve Rosser.Groups DyadicBlockMachine
noncomputable section

def packet (v : ℕ) : Packet :=
  if v≤40 then smallPacket v else if v≤88 then bankPacket (v-1) else buthePacket (v-1)

theorem packet_sound (bt : DusartReduction.ButheTheta2) {v : ℕ} (hi : v≤248) :
    (packet v).Sound (bucket v) := by
  unfold packet bucket;split_ifs with sm mid
  · exact smallPacket_sound sm
  · exact (show v-1+1=v by omega) ▸ bankPacket_sound (k:=v-1) (by omega) (by omega)
  · exact (show v-1+1=v by omega) ▸ buthePacket_sound bt (k:=v-1) (by omega) (by omega)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem active_small : ∀v:Fin 41,(smallPacket v).ell 1=0 ↔ smallGroup v=[] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem active_bank : ∀i:Fin 48,
    let k:=40+i.val
    0<(bankBounds (k+1)).1 ∧ 0<(bankPacket k).ell 1 := by decide +kernel

private theorem active_analytic : ∀i:Fin 160,
    let k:=88+i.val
    0<DyadicPrimeMass.butheLower Q k ∧ 0<(buthePacket k).ell 1 := by decide +kernel

/-- The numerical machine skips exactly the empty physical prime groups. -/
theorem skip_iff (bt : DusartReduction.ButheTheta2) {v : ℕ} (hi : v≤248) :
    (packet v).ell 1=0 ↔ primes v=[] := by
  have set : primes v=[] ↔ bucket v=∅ := by
    rw [←block_set, List.toFinset_eq_empty_iff]
  rw [set]
  by_cases small : v≤40
  · rw [packet,if_pos small,bucket,if_pos small,←small_set small,List.toFinset_eq_empty_iff]
    exact active_small ⟨v,by omega⟩
  have vs : v-1+1=v:=by omega
  have prove (lo : ℕ) (pos : 0<lo) (lower : (lo:ℝ)≤Q*(∑p∈blockPrimes v,(p:ℝ)⁻¹)) :
      bucket v≠∅ := by
    rw [bucket,if_neg small];intro empty;rw [empty,sum_empty,mul_zero] at lower
    exact (Nat.cast_pos.mpr pos : (0:ℝ)<lo).not_ge lower
  by_cases bank : v≤88
  · have size:=active_bank ⟨v-41,by omega⟩
    dsimp only at size;rw [show 40+(v-41)=v-1 by omega,vs] at size
    have ne:=prove _ size.1 (bank_bounds (by omega) bank).1
    rw [packet,if_neg small,if_pos bank];exact iff_of_false size.2.ne' ne
  · have size:=active_analytic ⟨v-89,by omega⟩
    dsimp only at size;rw [show 88+(v-89)=v-1 by omega] at size
    have m:=(DyadicPrimeMass.buthe_rounded bt Q (k:=v-1) (by omega) (by omega)).1
    rw [vs] at m
    have ne:=prove _ size.1 m
    rw [packet,if_neg small,if_neg bank];exact iff_of_false size.2.ne' ne

end
end LegendreP2.DyadicRosserSchedule
