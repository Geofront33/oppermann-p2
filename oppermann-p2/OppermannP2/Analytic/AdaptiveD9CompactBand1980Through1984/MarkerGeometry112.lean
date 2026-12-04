import OppermannP2.Analytic.AdaptiveD9CompactBand1980Through1984.MarkerGeometryBase

namespace OppermannP2.AdaptiveD9CompactBand1980Through1984

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem markerGeometry112 : MarkerGeometryBlock 112 16 := by decide +kernel

#print axioms markerGeometry112

end OppermannP2.AdaptiveD9CompactBand1980Through1984
