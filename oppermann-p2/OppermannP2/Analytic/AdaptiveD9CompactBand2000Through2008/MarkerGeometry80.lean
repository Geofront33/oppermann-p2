import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.MarkerGeometryBase

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem markerGeometry80 : MarkerGeometryBlock 80 16 := by decide +kernel

#print axioms markerGeometry80

end OppermannP2.AdaptiveD9CompactBand2000Through2008
