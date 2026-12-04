import OppermannP2.Analytic.AdaptiveD9CompactBand1995Through2000.PairGeometryBase

namespace OppermannP2.AdaptiveD9CompactBand1995Through2000

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem pairGeometry288 : PairGeometryBlock 288 32 := by decide +kernel

#print axioms pairGeometry288

end OppermannP2.AdaptiveD9CompactBand1995Through2000
