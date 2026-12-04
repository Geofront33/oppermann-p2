module

public import LegendreP2.JointRefinedAnchor16
public import LegendreP2.JointRefinedAnchor17

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S256
jointRefinedBlock% 256 from anchor256
end S256

namespace S257
jointRefinedBlock% 257 from S256.output
end S257

namespace S258
jointRefinedBlock% 258 from S257.output
end S258

namespace S259
jointRefinedBlock% 259 from S258.output
end S259

namespace S260
jointRefinedBlock% 260 from S259.output
end S260

namespace S261
jointRefinedBlock% 261 from S260.output
end S261

namespace S262
jointRefinedBlock% 262 from S261.output
end S262

namespace S263
jointRefinedBlock% 263 from S262.output
end S263

namespace S264
jointRefinedBlock% 264 from S263.output
end S264

namespace S265
jointRefinedBlock% 265 from S264.output
end S265

namespace S266
jointRefinedBlock% 266 from S265.output
end S266

namespace S267
jointRefinedBlock% 267 from S266.output
end S267

namespace S268
jointRefinedBlock% 268 from S267.output
end S268

namespace S269
jointRefinedBlock% 269 from S268.output
end S269

namespace S270
jointRefinedBlock% 270 from S269.output
end S270

namespace S271
jointRefinedBlock% 271 from S270.output
end S271

theorem end272 : S271.output=anchor272 := rfl

end LegendreP2.Joint.Packed.Refined
