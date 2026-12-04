module

public import LegendreP2.JointTrace00

@[expose] public section

namespace LegendreP2.Joint.Packed
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S1
jointBlock% 1 from S0.output
end S1

namespace S2
jointBlock% 2 from S1.output
end S2

namespace S3
jointBlock% 3 from S2.output
end S3

namespace S4
jointBlock% 4 from S3.output
end S4

end LegendreP2.Joint.Packed
