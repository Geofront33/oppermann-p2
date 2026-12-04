module

public import LegendreP2.JointTrace08

@[expose] public section

namespace LegendreP2.Joint.Packed
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S33
jointBlock% 33 from S32.output
end S33

namespace S34
jointBlock% 34 from S33.output
end S34

namespace S35
jointBlock% 35 from S34.output
end S35

namespace S36
jointBlock% 36 from S35.output
end S36

end LegendreP2.Joint.Packed
