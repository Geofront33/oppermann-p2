module

public import LegendreP2.JointRefinedAnchor06
public import LegendreP2.JointRefinedAnchor07

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S96
jointRefinedBlock% 96 from anchor96
end S96

namespace S97
jointRefinedBlock% 97 from S96.output
end S97

namespace S98
jointRefinedBlock% 98 from S97.output
end S98

namespace S99
jointRefinedBlock% 99 from S98.output
end S99

namespace S100
jointRefinedBlock% 100 from S99.output
end S100

namespace S101
jointRefinedBlock% 101 from S100.output
end S101

namespace S102
jointRefinedBlock% 102 from S101.output
end S102

namespace S103
jointRefinedBlock% 103 from S102.output
end S103

namespace S104
jointRefinedBlock% 104 from S103.output
end S104

namespace S105
jointRefinedBlock% 105 from S104.output
end S105

namespace S106
jointRefinedBlock% 106 from S105.output
end S106

namespace S107
jointRefinedBlock% 107 from S106.output
end S107

namespace S108
jointRefinedBlock% 108 from S107.output
end S108

namespace S109
jointRefinedBlock% 109 from S108.output
end S109

namespace S110
jointRefinedBlock% 110 from S109.output
end S110

namespace S111
jointRefinedBlock% 111 from S110.output
end S111

theorem end112 : S111.output=anchor112 := rfl

end LegendreP2.Joint.Packed.Refined
