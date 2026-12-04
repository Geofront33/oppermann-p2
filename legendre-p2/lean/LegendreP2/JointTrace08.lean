module

public import LegendreP2.JointTrace07

@[expose] public section

namespace LegendreP2.Joint.Packed
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S29
jointBlock% 29 from S28.output
end S29

namespace S30
jointBlock% 30 from S29.output
end S30

namespace S31
jointBlock% 31 from S30.output
end S31

namespace S32
jointBlock% 32 from S31.output
end S32

end LegendreP2.Joint.Packed
