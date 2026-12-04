module

public import LegendreP2.JointTrace15

@[expose] public section

namespace LegendreP2.Joint.Packed
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S61
jointBlock% 61 from S60.output
end S61

namespace S62
jointBlock% 62 from S61.output
end S62

namespace S63
jointBlock% 63 from S62.output
end S63

namespace S64
jointBlock% 64 from S63.output
end S64

end LegendreP2.Joint.Packed
