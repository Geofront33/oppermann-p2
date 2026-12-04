module

public import LegendreP2.JointRefinedAnchor04
public import LegendreP2.JointRefinedAnchor05

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S64
jointRefinedBlock% 64 from anchor64
end S64

namespace S65
jointRefinedBlock% 65 from S64.output
end S65

namespace S66
jointRefinedBlock% 66 from S65.output
end S66

namespace S67
jointRefinedBlock% 67 from S66.output
end S67

namespace S68
jointRefinedBlock% 68 from S67.output
end S68

namespace S69
jointRefinedBlock% 69 from S68.output
end S69

namespace S70
jointRefinedBlock% 70 from S69.output
end S70

namespace S71
jointRefinedBlock% 71 from S70.output
end S71

namespace S72
jointRefinedBlock% 72 from S71.output
end S72

namespace S73
jointRefinedBlock% 73 from S72.output
end S73

namespace S74
jointRefinedBlock% 74 from S73.output
end S74

namespace S75
jointRefinedBlock% 75 from S74.output
end S75

namespace S76
jointRefinedBlock% 76 from S75.output
end S76

namespace S77
jointRefinedBlock% 77 from S76.output
end S77

namespace S78
jointRefinedBlock% 78 from S77.output
end S78

namespace S79
jointRefinedBlock% 79 from S78.output
end S79

theorem end80 : S79.output=anchor80 := rfl

end LegendreP2.Joint.Packed.Refined
