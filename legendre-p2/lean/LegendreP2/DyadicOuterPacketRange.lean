module

public import LegendreP2.DyadicRowModel
public import LegendreP2.DyadicHeightChecks

@[expose] public section

namespace LegendreP2.DyadicRosserSchedule
open Finset BlockSieve Rosser.Groups DyadicBlockMachine
open DyadicBlockMachine.Trace (batch_mem)
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 0

/-- The four integer conditions needed to pass from a harmonic-mass
enclosure to a nonempty actual prime group. -/
def outerUsable (k : ℕ) : Bool :=
  let x:=2^min 50 (k/4)
  let b:=outerBounds k
  decide (2≤x ∧ 0<b.1 ∧ b.2<Q ∧ hNum x b.2<Q ∧ 0<(outerPacket k).ell 1)

certifyHeight% outerUsable,248,7944 as outer8192

theorem packet_of_usable (theta : DyadicPrimeMass.Theta4) {k : ℕ}
    (lo : 248≤k) (ok : outerUsable k=true) : (outerPacket k).Sound (blockPrimes (k+1)) := by
  have s:=of_decide_eq_true ok
  have b:=outer_bounds theta lo
  exact implicit_sound _ (fun _ hp=>(mem_block.mp hp).1) s.1 (fun _ hp=>DyadicPrimeMass.smallest_in_block hp)
    b.1 b.2 s.2.2.1 s.2.2.2.1

theorem packet_and_skip_to_8192 (bt : DusartReduction.ButheTheta2) (theta : DyadicPrimeMass.Theta4)
    {v : ℕ} (endp : v≤8192) : (widePacket v).Sound (bucket v) ∧ ((widePacket v).ell 1=0 ↔ primes v=[]) := by
  by_cases early : v≤386
  · exact ⟨widePacket_sound bt theta early,wide_skip_iff bt theta early⟩
  have live:=batch_mem outer8192 (i:=v-1) (by omega) (by omega)
  have lower : 248≤v-1:=by omega
  have size:=of_decide_eq_true live
  rw [widePacket,if_neg (by omega : ¬v≤248)]
  constructor
  · rw [bucket,if_neg (by omega)]
    exact (show v-1+1=v by omega) ▸ packet_of_usable theta lower live
  · apply iff_of_false size.2.2.2.2.ne'
    intro empty
    have e : blockPrimes v=∅ := by
      have h:=block_set v
      rw [empty,bucket,if_neg (by omega : ¬v≤40)] at h
      exact h.symm
    have m:=(outer_bounds theta lower).1
    rw [show v-1+1=v by omega,e,sum_empty,mul_zero] at m
    exact (Nat.cast_pos.mpr size.2.1 : (0:ℝ)<(outerBounds (v-1)).1).not_ge m

end
end LegendreP2.DyadicRosserSchedule
