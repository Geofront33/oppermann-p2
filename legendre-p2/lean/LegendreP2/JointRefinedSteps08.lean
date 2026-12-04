module

public import LegendreP2.JointRefinedAnchor08
public import LegendreP2.JointRefinedAnchor09

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S128
jointRefinedBlock% 128 from anchor128
end S128

namespace S129
jointRefinedBlock% 129 from S128.output
end S129

namespace S130
jointRefinedBlock% 130 from S129.output
end S130

namespace S131
jointRefinedBlock% 131 from S130.output
end S131

namespace S132
jointRefinedBlock% 132 from S131.output
end S132

namespace S133
jointRefinedBlock% 133 from S132.output
end S133

namespace S134
jointRefinedBlock% 134 from S133.output
end S134

namespace S135
jointRefinedBlock% 135 from S134.output
end S135

namespace S136
jointRefinedBlock% 136 from S135.output
end S136

namespace S137
jointRefinedBlock% 137 from S136.output
end S137

namespace S138
jointRefinedBlock% 138 from S137.output
end S138

namespace S139
jointRefinedBlock% 139 from S138.output
end S139

namespace S140
jointRefinedBlock% 140 from S139.output
end S140

namespace S141
jointRefinedBlock% 141 from S140.output
end S141

namespace S142
jointRefinedBlock% 142 from S141.output
end S142

namespace S143
jointRefinedBlock% 143 from S142.output
end S143

theorem end144 : S143.output=anchor144 := rfl

end LegendreP2.Joint.Packed.Refined
