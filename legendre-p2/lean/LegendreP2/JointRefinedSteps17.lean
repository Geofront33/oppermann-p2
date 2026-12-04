module

public import LegendreP2.JointRefinedAnchor17
public import LegendreP2.JointRefinedAnchor18

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S272
jointRefinedBlock% 272 from anchor272
end S272

namespace S273
jointRefinedBlock% 273 from S272.output
end S273

namespace S274
jointRefinedBlock% 274 from S273.output
end S274

namespace S275
jointRefinedBlock% 275 from S274.output
end S275

namespace S276
jointRefinedBlock% 276 from S275.output
end S276

namespace S277
jointRefinedBlock% 277 from S276.output
end S277

namespace S278
jointRefinedBlock% 278 from S277.output
end S278

namespace S279
jointRefinedBlock% 279 from S278.output
end S279

namespace S280
jointRefinedBlock% 280 from S279.output
end S280

namespace S281
jointRefinedBlock% 281 from S280.output
end S281

namespace S282
jointRefinedBlock% 282 from S281.output
end S282

namespace S283
jointRefinedBlock% 283 from S282.output
end S283

namespace S284
jointRefinedBlock% 284 from S283.output
end S284

namespace S285
jointRefinedBlock% 285 from S284.output
end S285

namespace S286
jointRefinedBlock% 286 from S285.output
end S286

namespace S287
jointRefinedBlock% 287 from S286.output
end S287

theorem end288 : S287.output=anchor288 := rfl

end LegendreP2.Joint.Packed.Refined
