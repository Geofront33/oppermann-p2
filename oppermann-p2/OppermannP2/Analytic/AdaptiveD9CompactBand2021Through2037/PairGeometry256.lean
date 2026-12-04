import OppermannP2.Analytic.AdaptiveD9CompactBand2021Through2037.PairGeometryBase

namespace OppermannP2.AdaptiveD9CompactBand2021Through2037

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem pairGeometry256 : PairGeometryBlock 256 64 := by decide +kernel

#print axioms pairGeometry256

end OppermannP2.AdaptiveD9CompactBand2021Through2037
