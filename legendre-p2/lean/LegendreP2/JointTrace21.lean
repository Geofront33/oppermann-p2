module

public import LegendreP2.JointTrace20

@[expose] public section

namespace LegendreP2.Joint.Packed
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S81
jointBlock% 81 from S80.output
end S81

namespace S82
jointBlock% 82 from S81.output
end S82

namespace S83
jointBlock% 83 from S82.output
end S83

namespace S84
jointBlock% 84 from S83.output
end S84

end LegendreP2.Joint.Packed
