module

public import LegendreP2.JointTrace05

@[expose] public section

namespace LegendreP2.Joint.Packed
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S21
jointBlock% 21 from S20.output
end S21

namespace S22
jointBlock% 22 from S21.output
end S22

namespace S23
jointBlock% 23 from S22.output
end S23

namespace S24
jointBlock% 24 from S23.output
end S24

end LegendreP2.Joint.Packed
