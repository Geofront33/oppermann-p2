import OppermannP2.Analytic.AdaptiveD9CompactD3.Shared2096.QuarterSeed
import OppermannP2.HalfTableHighReadout

namespace OppermannP2.HalfTable.Packed.AdaptiveD9CompactD3.Shared2096.Through193

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option trace.Oppermann.packedD3 true

checkPackedQuarterStrideStage% 1057, 88, 105, 8, QuarterSeed.output

noncomputable def table : Table := expandQuarter output

theorem sound {n A : ℕ} (hn : 2^48 ≤ n) (height : 2^2096 ≤ ((n+1)^2-1)^4) :
    Bounds 0 n A 4225 (quarterPrefix 193) table :=
  runQuarter4_sound (by decide : 88 ≤ 88) (QuarterSeed.sound hn height) checked

#print axioms sound

end OppermannP2.HalfTable.Packed.AdaptiveD9CompactD3.Shared2096.Through193
