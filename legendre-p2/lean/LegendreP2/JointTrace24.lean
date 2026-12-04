module

public import LegendreP2.JointTrace23

@[expose] public section

namespace LegendreP2.Joint.Packed
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S93
jointBlock% 93 from S92.output
end S93

namespace S94
jointBlock% 94 from S93.output
end S94

namespace S95
jointBlock% 95 from S94.output
end S95

end LegendreP2.Joint.Packed
