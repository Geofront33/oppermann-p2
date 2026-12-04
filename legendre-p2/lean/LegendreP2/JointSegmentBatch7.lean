module

public import LegendreP2.JointSegmentWitness

@[expose] public section

namespace LegendreP2.Joint.PrimeSegments
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000
set_option Elab.async false

namespace S60
jointPrimeSegment% 60
end S60

namespace S61
jointPrimeSegment% 61
end S61

namespace S62
jointPrimeSegment% 62
end S62

namespace S63
jointPrimeSegment% 63
end S63

end LegendreP2.Joint.PrimeSegments
