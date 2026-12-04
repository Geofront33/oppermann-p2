import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.PairGeometryBase

namespace OppermannP2.AdaptiveD9CompactBand2224Through2233

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem pairGeometry128 : PairGeometryBlock 128 32 := by decide +kernel

#print axioms pairGeometry128

theorem pairGeometry160 : PairGeometryBlock 160 32 := by decide +kernel

#print axioms pairGeometry160

theorem pairGeometry192 : PairGeometryBlock 192 32 := by decide +kernel

#print axioms pairGeometry192

theorem pairGeometry224 : PairGeometryBlock 224 32 := by decide +kernel

#print axioms pairGeometry224

end OppermannP2.AdaptiveD9CompactBand2224Through2233
