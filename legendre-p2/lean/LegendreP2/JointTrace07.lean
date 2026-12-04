module

public import LegendreP2.JointTrace06

@[expose] public section

namespace LegendreP2.Joint.Packed
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S25
jointBlock% 25 from S24.output
end S25

namespace S26
jointBlock% 26 from S25.output
end S26

namespace S27
jointBlock% 27 from S26.output
end S27

namespace S28
jointBlock% 28 from S27.output
end S28

end LegendreP2.Joint.Packed
