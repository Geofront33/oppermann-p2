module

public import LegendreP2.JointRefinedAnchor09
public import LegendreP2.JointRefinedAnchor10

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S144
jointRefinedBlock% 144 from anchor144
end S144

namespace S145
jointRefinedBlock% 145 from S144.output
end S145

namespace S146
jointRefinedBlock% 146 from S145.output
end S146

namespace S147
jointRefinedBlock% 147 from S146.output
end S147

namespace S148
jointRefinedBlock% 148 from S147.output
end S148

namespace S149
jointRefinedBlock% 149 from S148.output
end S149

namespace S150
jointRefinedBlock% 150 from S149.output
end S150

namespace S151
jointRefinedBlock% 151 from S150.output
end S151

namespace S152
jointRefinedBlock% 152 from S151.output
end S152

namespace S153
jointRefinedBlock% 153 from S152.output
end S153

namespace S154
jointRefinedBlock% 154 from S153.output
end S154

namespace S155
jointRefinedBlock% 155 from S154.output
end S155

namespace S156
jointRefinedBlock% 156 from S155.output
end S156

namespace S157
jointRefinedBlock% 157 from S156.output
end S157

namespace S158
jointRefinedBlock% 158 from S157.output
end S158

namespace S159
jointRefinedBlock% 159 from S158.output
end S159

theorem end160 : S159.output=anchor160 := rfl

end LegendreP2.Joint.Packed.Refined
