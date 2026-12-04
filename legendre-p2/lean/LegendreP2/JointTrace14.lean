module

public import LegendreP2.JointTrace13

@[expose] public section

namespace LegendreP2.Joint.Packed
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S53
jointBlock% 53 from S52.output
end S53

namespace S54
jointBlock% 54 from S53.output
end S54

namespace S55
jointBlock% 55 from S54.output
end S55

namespace S56
jointBlock% 56 from S55.output
end S56

end LegendreP2.Joint.Packed
