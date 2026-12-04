module

public import LegendreP2.JointTrace21

@[expose] public section

namespace LegendreP2.Joint.Packed
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S85
jointBlock% 85 from S84.output
end S85

namespace S86
jointBlock% 86 from S85.output
end S86

namespace S87
jointBlock% 87 from S86.output
end S87

namespace S88
jointBlock% 88 from S87.output
end S88

end LegendreP2.Joint.Packed
