module

public import LegendreP2.JointTrace14

@[expose] public section

namespace LegendreP2.Joint.Packed
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S57
jointBlock% 57 from S56.output
end S57

namespace S58
jointBlock% 58 from S57.output
end S58

namespace S59
jointBlock% 59 from S58.output
end S59

namespace S60
jointBlock% 60 from S59.output
end S60

end LegendreP2.Joint.Packed
