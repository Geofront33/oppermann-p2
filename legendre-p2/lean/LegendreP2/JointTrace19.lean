module

public import LegendreP2.JointTrace18

@[expose] public section

namespace LegendreP2.Joint.Packed
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S73
jointBlock% 73 from S72.output
end S73

namespace S74
jointBlock% 74 from S73.output
end S74

namespace S75
jointBlock% 75 from S74.output
end S75

namespace S76
jointBlock% 76 from S75.output
end S76

end LegendreP2.Joint.Packed
