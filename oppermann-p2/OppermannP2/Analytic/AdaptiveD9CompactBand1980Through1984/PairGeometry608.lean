import OppermannP2.Analytic.AdaptiveD9CompactBand1980Through1984.PairGeometryBase

namespace OppermannP2.AdaptiveD9CompactBand1980Through1984

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem pairGeometry608 : PairGeometryBlock 608 22 := by decide +kernel

#print axioms pairGeometry608

end OppermannP2.AdaptiveD9CompactBand1980Through1984
