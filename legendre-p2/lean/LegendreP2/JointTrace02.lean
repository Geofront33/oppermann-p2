module

public import LegendreP2.JointTrace01

@[expose] public section

namespace LegendreP2.Joint.Packed
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S5
jointBlock% 5 from S4.output
end S5

namespace S6
jointBlock% 6 from S5.output
end S6

namespace S7
jointBlock% 7 from S6.output
end S7

namespace S8
jointBlock% 8 from S7.output
end S8

end LegendreP2.Joint.Packed
