module

public import LegendreP2.JointTrace10

@[expose] public section

namespace LegendreP2.Joint.Packed
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S41
jointBlock% 41 from S40.output
end S41

namespace S42
jointBlock% 42 from S41.output
end S42

namespace S43
jointBlock% 43 from S42.output
end S43

namespace S44
jointBlock% 44 from S43.output
end S44

end LegendreP2.Joint.Packed
