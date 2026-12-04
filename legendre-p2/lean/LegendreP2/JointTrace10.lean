module

public import LegendreP2.JointTrace09

@[expose] public section

namespace LegendreP2.Joint.Packed
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S37
jointBlock% 37 from S36.output
end S37

namespace S38
jointBlock% 38 from S37.output
end S38

namespace S39
jointBlock% 39 from S38.output
end S39

namespace S40
jointBlock% 40 from S39.output
end S40

end LegendreP2.Joint.Packed
