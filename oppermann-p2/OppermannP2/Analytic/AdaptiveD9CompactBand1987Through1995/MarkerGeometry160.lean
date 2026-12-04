import OppermannP2.Analytic.AdaptiveD9CompactBand1987Through1995.MarkerGeometryBase

namespace OppermannP2.AdaptiveD9CompactBand1987Through1995

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem markerGeometry160 : MarkerGeometryBlock 160 16 := by decide +kernel

#print axioms markerGeometry160

end OppermannP2.AdaptiveD9CompactBand1987Through1995
