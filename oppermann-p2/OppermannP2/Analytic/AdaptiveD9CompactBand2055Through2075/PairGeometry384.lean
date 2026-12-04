import OppermannP2.Analytic.AdaptiveD9CompactBand2055Through2075.PairGeometryBase

namespace OppermannP2.AdaptiveD9CompactBand2055Through2075

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem pairGeometry384 : PairGeometryBlock 384 32 := by decide +kernel

#print axioms pairGeometry384

end OppermannP2.AdaptiveD9CompactBand2055Through2075
