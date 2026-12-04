import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.PairGeometryBase

namespace OppermannP2.AdaptiveD9CompactBand2233Through2251

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem pairGeometry384 : PairGeometryBlock 384 32 := by decide +kernel

#print axioms pairGeometry384

theorem pairGeometry416 : PairGeometryBlock 416 32 := by decide +kernel

#print axioms pairGeometry416

theorem pairGeometry448 : PairGeometryBlock 448 16 := by decide +kernel

#print axioms pairGeometry448

end OppermannP2.AdaptiveD9CompactBand2233Through2251
