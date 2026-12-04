module

public import LegendreP2.JointTrace11

@[expose] public section

namespace LegendreP2.Joint.Packed
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S45
jointBlock% 45 from S44.output
end S45

namespace S46
jointBlock% 46 from S45.output
end S46

namespace S47
jointBlock% 47 from S46.output
end S47

namespace S48
jointBlock% 48 from S47.output
end S48

end LegendreP2.Joint.Packed
