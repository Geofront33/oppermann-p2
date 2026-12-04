module

public import LegendreP2.JointTrace04

@[expose] public section

namespace LegendreP2.Joint.Packed
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S17
jointBlock% 17 from S16.output
end S17

namespace S18
jointBlock% 18 from S17.output
end S18

namespace S19
jointBlock% 19 from S18.output
end S19

namespace S20
jointBlock% 20 from S19.output
end S20

end LegendreP2.Joint.Packed
