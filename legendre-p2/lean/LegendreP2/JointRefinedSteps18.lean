module

public import LegendreP2.JointRefinedAnchor18
public import LegendreP2.JointRefinedAnchor19

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S288
jointRefinedBlock% 288 from anchor288
end S288

namespace S289
jointRefinedBlock% 289 from S288.output
end S289

namespace S290
jointRefinedBlock% 290 from S289.output
end S290

namespace S291
jointRefinedBlock% 291 from S290.output
end S291

namespace S292
jointRefinedBlock% 292 from S291.output
end S292

namespace S293
jointRefinedBlock% 293 from S292.output
end S293

namespace S294
jointRefinedBlock% 294 from S293.output
end S294

namespace S295
jointRefinedBlock% 295 from S294.output
end S295

namespace S296
jointRefinedBlock% 296 from S295.output
end S296

namespace S297
jointRefinedBlock% 297 from S296.output
end S297

namespace S298
jointRefinedBlock% 298 from S297.output
end S298

namespace S299
jointRefinedBlock% 299 from S298.output
end S299

namespace S300
jointRefinedBlock% 300 from S299.output
end S300

namespace S301
jointRefinedBlock% 301 from S300.output
end S301

namespace S302
jointRefinedBlock% 302 from S301.output
end S302

namespace S303
jointRefinedBlock% 303 from S302.output
end S303

theorem end304 : S303.output=anchor304 := rfl

end LegendreP2.Joint.Packed.Refined
