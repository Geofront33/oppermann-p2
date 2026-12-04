module

public import LegendreP2.JointTrace02

@[expose] public section

namespace LegendreP2.Joint.Packed
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S9
jointBlock% 9 from S8.output
end S9

namespace S10
jointBlock% 10 from S9.output
end S10

namespace S11
jointBlock% 11 from S10.output
end S11

namespace S12
jointBlock% 12 from S11.output
end S12

end LegendreP2.Joint.Packed
