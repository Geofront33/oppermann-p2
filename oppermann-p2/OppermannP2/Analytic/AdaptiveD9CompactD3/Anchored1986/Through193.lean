import OppermannP2.Analytic.AdaptiveD9CompactD3.Anchored1986.QuarterSeed
import OppermannP2.HalfTableHighReadout

namespace OppermannP2.HalfTable.Packed.AdaptiveD9CompactD3.Anchored1986.Through193

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option trace.Oppermann.packedD3 true

checkPackedQuarterStrideStage% 1000, 88, 105, 8, QuarterSeed.output

noncomputable def table : Table := expandQuarter output

theorem sound {n A : ℕ} (hn : 2^48 ≤ n) (height : 2^1986 ≤ ((n+1)^2-1)^4) :
    Bounds 0 n A 3997 (quarterPrefix 193) table :=
  runQuarter4_sound (by decide : 88 ≤ 88) (QuarterSeed.sound hn height) checked

theorem rough_eq : scale-table false 0 = 8788225126832 := by
  change scale-read output false 0 = _
  decide +kernel

#print axioms sound
#print axioms rough_eq

end OppermannP2.HalfTable.Packed.AdaptiveD9CompactD3.Anchored1986.Through193
