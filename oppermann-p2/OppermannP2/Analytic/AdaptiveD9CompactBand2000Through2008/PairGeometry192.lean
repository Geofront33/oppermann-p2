import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.PairGeometryBase

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem pairGeometry192 : PairGeometryBlock 192 64 := by decide +kernel

#print axioms pairGeometry192

end OppermannP2.AdaptiveD9CompactBand2000Through2008
