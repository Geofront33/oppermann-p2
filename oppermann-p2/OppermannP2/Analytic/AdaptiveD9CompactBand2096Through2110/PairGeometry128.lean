import OppermannP2.Analytic.AdaptiveD9CompactBand2096Through2110.PairGeometryBase

namespace OppermannP2.AdaptiveD9CompactBand2096Through2110

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem pairGeometry128 : PairGeometryBlock 128 32 := by decide +kernel

#print axioms pairGeometry128

end OppermannP2.AdaptiveD9CompactBand2096Through2110
