module

public import LegendreP2.JointRefinedAnchor15
public import LegendreP2.JointRefinedAnchor16

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S240
jointRefinedBlock% 240 from anchor240
end S240

namespace S241
jointRefinedBlock% 241 from S240.output
end S241

namespace S242
jointRefinedBlock% 242 from S241.output
end S242

namespace S243
jointRefinedBlock% 243 from S242.output
end S243

namespace S244
jointRefinedBlock% 244 from S243.output
end S244

namespace S245
jointRefinedBlock% 245 from S244.output
end S245

namespace S246
jointRefinedBlock% 246 from S245.output
end S246

namespace S247
jointRefinedBlock% 247 from S246.output
end S247

namespace S248
jointRefinedBlock% 248 from S247.output
end S248

namespace S249
jointRefinedBlock% 249 from S248.output
end S249

namespace S250
jointRefinedBlock% 250 from S249.output
end S250

namespace S251
jointRefinedBlock% 251 from S250.output
end S251

namespace S252
jointRefinedBlock% 252 from S251.output
end S252

namespace S253
jointRefinedBlock% 253 from S252.output
end S253

namespace S254
jointRefinedBlock% 254 from S253.output
end S254

namespace S255
jointRefinedBlock% 255 from S254.output
end S255

theorem end256 : S255.output=anchor256 := rfl

end LegendreP2.Joint.Packed.Refined
