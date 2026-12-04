module

public import LegendreP2.JointRefinedAnchor24

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S384
jointRefinedBlock% 384 from anchor384
end S384

namespace S385
jointRefinedBlock% 385 from S384.output
end S385

end LegendreP2.Joint.Packed.Refined
