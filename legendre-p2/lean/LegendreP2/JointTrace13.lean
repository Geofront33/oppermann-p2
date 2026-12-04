module

public import LegendreP2.JointTrace12

@[expose] public section

namespace LegendreP2.Joint.Packed
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S49
jointBlock% 49 from S48.output
end S49

namespace S50
jointBlock% 50 from S49.output
end S50

namespace S51
jointBlock% 51 from S50.output
end S51

namespace S52
jointBlock% 52 from S51.output
end S52

end LegendreP2.Joint.Packed
