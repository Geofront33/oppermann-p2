module

public import LegendreP2.JointTrace22

@[expose] public section

namespace LegendreP2.Joint.Packed
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S89
jointBlock% 89 from S88.output
end S89

namespace S90
jointBlock% 90 from S89.output
end S90

namespace S91
jointBlock% 91 from S90.output
end S91

namespace S92
jointBlock% 92 from S91.output
end S92

end LegendreP2.Joint.Packed
