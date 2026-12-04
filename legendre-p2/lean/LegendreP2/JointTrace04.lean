module

public import LegendreP2.JointTrace03

@[expose] public section

namespace LegendreP2.Joint.Packed
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S13
jointBlock% 13 from S12.output
end S13

namespace S14
jointBlock% 14 from S13.output
end S14

namespace S15
jointBlock% 15 from S14.output
end S15

namespace S16
jointBlock% 16 from S15.output
end S16

end LegendreP2.Joint.Packed
