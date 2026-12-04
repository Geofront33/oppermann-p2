module

public import LegendreP2.JointTrace16

@[expose] public section

namespace LegendreP2.Joint.Packed
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S65
jointBlock% 65 from S64.output
end S65

namespace S66
jointBlock% 66 from S65.output
end S66

namespace S67
jointBlock% 67 from S66.output
end S67

namespace S68
jointBlock% 68 from S67.output
end S68

end LegendreP2.Joint.Packed
