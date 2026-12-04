module

public import LegendreP2.JointRefinedAnchor11
public import LegendreP2.JointRefinedAnchor12

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S176
jointRefinedBlock% 176 from anchor176
end S176

namespace S177
jointRefinedBlock% 177 from S176.output
end S177

namespace S178
jointRefinedBlock% 178 from S177.output
end S178

namespace S179
jointRefinedBlock% 179 from S178.output
end S179

namespace S180
jointRefinedBlock% 180 from S179.output
end S180

namespace S181
jointRefinedBlock% 181 from S180.output
end S181

namespace S182
jointRefinedBlock% 182 from S181.output
end S182

namespace S183
jointRefinedBlock% 183 from S182.output
end S183

namespace S184
jointRefinedBlock% 184 from S183.output
end S184

namespace S185
jointRefinedBlock% 185 from S184.output
end S185

namespace S186
jointRefinedBlock% 186 from S185.output
end S186

namespace S187
jointRefinedBlock% 187 from S186.output
end S187

namespace S188
jointRefinedBlock% 188 from S187.output
end S188

namespace S189
jointRefinedBlock% 189 from S188.output
end S189

namespace S190
jointRefinedBlock% 190 from S189.output
end S190

namespace S191
jointRefinedBlock% 191 from S190.output
end S191

theorem end192 : S191.output=anchor192 := rfl

end LegendreP2.Joint.Packed.Refined
