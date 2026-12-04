import OppermannP2.Analytic.AdaptiveD9CompactBand1995Through2000.MarkerGeometryBase

namespace OppermannP2.AdaptiveD9CompactBand1995Through2000

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem markerGeometry48 : MarkerGeometryBlock 48 16 := by decide +kernel

#print axioms markerGeometry48

end OppermannP2.AdaptiveD9CompactBand1995Through2000
