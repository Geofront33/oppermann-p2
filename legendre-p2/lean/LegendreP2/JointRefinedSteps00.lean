module

public import LegendreP2.JointRefinedAnchor00
public import LegendreP2.JointRefinedAnchor01

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S0
jointRefinedBlock% 0 from anchor0
end S0

namespace S1
jointRefinedBlock% 1 from S0.output
end S1

namespace S2
jointRefinedBlock% 2 from S1.output
end S2

namespace S3
jointRefinedBlock% 3 from S2.output
end S3

namespace S4
jointRefinedBlock% 4 from S3.output
end S4

namespace S5
jointRefinedBlock% 5 from S4.output
end S5

namespace S6
jointRefinedBlock% 6 from S5.output
end S6

namespace S7
jointRefinedBlock% 7 from S6.output
end S7

namespace S8
jointRefinedBlock% 8 from S7.output
end S8

namespace S9
jointRefinedBlock% 9 from S8.output
end S9

namespace S10
jointRefinedBlock% 10 from S9.output
end S10

namespace S11
jointRefinedBlock% 11 from S10.output
end S11

namespace S12
jointRefinedBlock% 12 from S11.output
end S12

namespace S13
jointRefinedBlock% 13 from S12.output
end S13

namespace S14
jointRefinedBlock% 14 from S13.output
end S14

namespace S15
jointRefinedBlock% 15 from S14.output
end S15

theorem end16 : S15.output=anchor16 := rfl

end LegendreP2.Joint.Packed.Refined
