import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.PairGeometryBase

namespace OppermannP2.AdaptiveD9CompactBand2168Through2183

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem pairGeometry0 : PairGeometryBlock 0 32 := by decide +kernel

#print axioms pairGeometry0

theorem pairGeometry32 : PairGeometryBlock 32 32 := by decide +kernel

#print axioms pairGeometry32

theorem pairGeometry64 : PairGeometryBlock 64 32 := by decide +kernel

#print axioms pairGeometry64

theorem pairGeometry96 : PairGeometryBlock 96 32 := by decide +kernel

#print axioms pairGeometry96

end OppermannP2.AdaptiveD9CompactBand2168Through2183
