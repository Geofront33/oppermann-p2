module

public import LegendreP2.JointSegmentWitness

@[expose] public section

namespace LegendreP2.Joint.PrimeSegments
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000
set_option Elab.async false

namespace S5
jointPrimeSegment% 5
end S5

namespace S6
jointPrimeSegment% 6
end S6

namespace S7
jointPrimeSegment% 7
end S7

namespace S8
jointPrimeSegment% 8
end S8

namespace S9
jointPrimeSegment% 9
end S9

namespace S10
jointPrimeSegment% 10
end S10

namespace S11
jointPrimeSegment% 11
end S11

end LegendreP2.Joint.PrimeSegments
