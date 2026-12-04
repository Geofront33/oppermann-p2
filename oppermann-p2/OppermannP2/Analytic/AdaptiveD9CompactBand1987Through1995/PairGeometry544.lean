import OppermannP2.Analytic.AdaptiveD9CompactBand1987Through1995.PairGeometryBase

namespace OppermannP2.AdaptiveD9CompactBand1987Through1995

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem pairGeometry544 : PairGeometryBlock 544 32 := by decide +kernel

#print axioms pairGeometry544

end OppermannP2.AdaptiveD9CompactBand1987Through1995
