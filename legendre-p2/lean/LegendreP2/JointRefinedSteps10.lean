module

public import LegendreP2.JointRefinedAnchor10
public import LegendreP2.JointRefinedAnchor11

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S160
jointRefinedBlock% 160 from anchor160
end S160

namespace S161
jointRefinedBlock% 161 from S160.output
end S161

namespace S162
jointRefinedBlock% 162 from S161.output
end S162

namespace S163
jointRefinedBlock% 163 from S162.output
end S163

namespace S164
jointRefinedBlock% 164 from S163.output
end S164

namespace S165
jointRefinedBlock% 165 from S164.output
end S165

namespace S166
jointRefinedBlock% 166 from S165.output
end S166

namespace S167
jointRefinedBlock% 167 from S166.output
end S167

namespace S168
jointRefinedBlock% 168 from S167.output
end S168

namespace S169
jointRefinedBlock% 169 from S168.output
end S169

namespace S170
jointRefinedBlock% 170 from S169.output
end S170

namespace S171
jointRefinedBlock% 171 from S170.output
end S171

namespace S172
jointRefinedBlock% 172 from S171.output
end S172

namespace S173
jointRefinedBlock% 173 from S172.output
end S173

namespace S174
jointRefinedBlock% 174 from S173.output
end S174

namespace S175
jointRefinedBlock% 175 from S174.output
end S175

theorem end176 : S175.output=anchor176 := rfl

end LegendreP2.Joint.Packed.Refined
