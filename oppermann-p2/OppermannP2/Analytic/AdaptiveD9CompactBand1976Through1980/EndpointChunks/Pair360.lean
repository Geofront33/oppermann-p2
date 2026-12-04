import OppermannP2.Analytic.AdaptiveD9CompactBand1976Through1980.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1976Through1980

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointPair0At360 : pairEndpointPart 0 ⟨0, by decide⟩ 360 18=4443405143 := by
  decide +kernel

theorem endpointPair2At360 : pairEndpointPart 0 ⟨1, by decide⟩ 360 18=4508601584 := by
  decide +kernel

theorem endpointPair1At360 : pairEndpointPart 1 ⟨0, by decide⟩ 360 18=4484212074 := by
  decide +kernel

theorem endpointPair3At360 : pairEndpointPart 1 ⟨1, by decide⟩ 360 18=4544563323 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1976Through1980
