module

public import LegendreP2.JointRefinedAnchor14
public import LegendreP2.JointRefinedAnchor15

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S224
jointRefinedBlock% 224 from anchor224
end S224

namespace S225
jointRefinedBlock% 225 from S224.output
end S225

namespace S226
jointRefinedBlock% 226 from S225.output
end S226

namespace S227
jointRefinedBlock% 227 from S226.output
end S227

namespace S228
jointRefinedBlock% 228 from S227.output
end S228

namespace S229
jointRefinedBlock% 229 from S228.output
end S229

namespace S230
jointRefinedBlock% 230 from S229.output
end S230

namespace S231
jointRefinedBlock% 231 from S230.output
end S231

namespace S232
jointRefinedBlock% 232 from S231.output
end S232

namespace S233
jointRefinedBlock% 233 from S232.output
end S233

namespace S234
jointRefinedBlock% 234 from S233.output
end S234

namespace S235
jointRefinedBlock% 235 from S234.output
end S235

namespace S236
jointRefinedBlock% 236 from S235.output
end S236

namespace S237
jointRefinedBlock% 237 from S236.output
end S237

namespace S238
jointRefinedBlock% 238 from S237.output
end S238

namespace S239
jointRefinedBlock% 239 from S238.output
end S239

theorem end240 : S239.output=anchor240 := rfl

end LegendreP2.Joint.Packed.Refined
