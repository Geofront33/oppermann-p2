import OppermannP2.Analytic.AdaptiveD9CompactD3.Shared2037.QuarterSeed
import OppermannP2.HalfTableHighReadout

namespace OppermannP2.HalfTable.Packed.AdaptiveD9CompactD3.Shared2037.Through193

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option trace.Oppermann.packedD3 true

checkPackedQuarterStrideStage% 1027, 88, 105, 8, QuarterSeed.output

noncomputable def table : Table := expandQuarter output

theorem sound {n A : ℕ} (hn : 2^48 ≤ n) (height : 2^2037 ≤ ((n+1)^2-1)^4) :
    Bounds 0 n A 4105 (quarterPrefix 193) table :=
  runQuarter4_sound (by decide : 88 ≤ 88) (QuarterSeed.sound hn height) checked

#print axioms sound

end OppermannP2.HalfTable.Packed.AdaptiveD9CompactD3.Shared2037.Through193
