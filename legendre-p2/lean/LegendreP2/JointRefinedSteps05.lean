module

public import LegendreP2.JointRefinedAnchor05
public import LegendreP2.JointRefinedAnchor06

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S80
jointRefinedBlock% 80 from anchor80
end S80

namespace S81
jointRefinedBlock% 81 from S80.output
end S81

namespace S82
jointRefinedBlock% 82 from S81.output
end S82

namespace S83
jointRefinedBlock% 83 from S82.output
end S83

namespace S84
jointRefinedBlock% 84 from S83.output
end S84

namespace S85
jointRefinedBlock% 85 from S84.output
end S85

namespace S86
jointRefinedBlock% 86 from S85.output
end S86

namespace S87
jointRefinedBlock% 87 from S86.output
end S87

namespace S88
jointRefinedBlock% 88 from S87.output
end S88

namespace S89
jointRefinedBlock% 89 from S88.output
end S89

namespace S90
jointRefinedBlock% 90 from S89.output
end S90

namespace S91
jointRefinedBlock% 91 from S90.output
end S91

namespace S92
jointRefinedBlock% 92 from S91.output
end S92

namespace S93
jointRefinedBlock% 93 from S92.output
end S93

namespace S94
jointRefinedBlock% 94 from S93.output
end S94

namespace S95
jointRefinedBlock% 95 from S94.output
end S95

theorem end96 : S95.output=anchor96 := rfl

end LegendreP2.Joint.Packed.Refined
