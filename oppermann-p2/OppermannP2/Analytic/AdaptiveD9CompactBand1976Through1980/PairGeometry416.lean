import OppermannP2.Analytic.AdaptiveD9CompactBand1976Through1980.PairGeometryBase

namespace OppermannP2.AdaptiveD9CompactBand1976Through1980

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem pairGeometry416 : PairGeometryBlock 416 32 := by decide +kernel

#print axioms pairGeometry416

end OppermannP2.AdaptiveD9CompactBand1976Through1980
