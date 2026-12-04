module

public import LegendreP2.JointTrace19

@[expose] public section

namespace LegendreP2.Joint.Packed
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S77
jointBlock% 77 from S76.output
end S77

namespace S78
jointBlock% 78 from S77.output
end S78

namespace S79
jointBlock% 79 from S78.output
end S79

namespace S80
jointBlock% 80 from S79.output
end S80

end LegendreP2.Joint.Packed
