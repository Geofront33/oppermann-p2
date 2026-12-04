module

public import LegendreP2.JointRefinedAnchor07
public import LegendreP2.JointRefinedAnchor08

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S112
jointRefinedBlock% 112 from anchor112
end S112

namespace S113
jointRefinedBlock% 113 from S112.output
end S113

namespace S114
jointRefinedBlock% 114 from S113.output
end S114

namespace S115
jointRefinedBlock% 115 from S114.output
end S115

namespace S116
jointRefinedBlock% 116 from S115.output
end S116

namespace S117
jointRefinedBlock% 117 from S116.output
end S117

namespace S118
jointRefinedBlock% 118 from S117.output
end S118

namespace S119
jointRefinedBlock% 119 from S118.output
end S119

namespace S120
jointRefinedBlock% 120 from S119.output
end S120

namespace S121
jointRefinedBlock% 121 from S120.output
end S121

namespace S122
jointRefinedBlock% 122 from S121.output
end S122

namespace S123
jointRefinedBlock% 123 from S122.output
end S123

namespace S124
jointRefinedBlock% 124 from S123.output
end S124

namespace S125
jointRefinedBlock% 125 from S124.output
end S125

namespace S126
jointRefinedBlock% 126 from S125.output
end S126

namespace S127
jointRefinedBlock% 127 from S126.output
end S127

theorem end128 : S127.output=anchor128 := rfl

end LegendreP2.Joint.Packed.Refined
