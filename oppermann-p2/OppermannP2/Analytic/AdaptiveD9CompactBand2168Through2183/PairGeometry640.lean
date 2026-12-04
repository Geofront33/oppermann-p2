import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.PairGeometryBase

namespace OppermannP2.AdaptiveD9CompactBand2168Through2183

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem pairGeometry640 : PairGeometryBlock 640 32 := by decide +kernel

#print axioms pairGeometry640

theorem pairGeometry672 : PairGeometryBlock 672 28 := by decide +kernel

#print axioms pairGeometry672

end OppermannP2.AdaptiveD9CompactBand2168Through2183
