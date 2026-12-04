module

public import LegendreP2.JointRefinedAnchor19
public import LegendreP2.JointRefinedAnchor20

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S304
jointRefinedBlock% 304 from anchor304
end S304

namespace S305
jointRefinedBlock% 305 from S304.output
end S305

namespace S306
jointRefinedBlock% 306 from S305.output
end S306

namespace S307
jointRefinedBlock% 307 from S306.output
end S307

namespace S308
jointRefinedBlock% 308 from S307.output
end S308

namespace S309
jointRefinedBlock% 309 from S308.output
end S309

namespace S310
jointRefinedBlock% 310 from S309.output
end S310

namespace S311
jointRefinedBlock% 311 from S310.output
end S311

namespace S312
jointRefinedBlock% 312 from S311.output
end S312

namespace S313
jointRefinedBlock% 313 from S312.output
end S313

namespace S314
jointRefinedBlock% 314 from S313.output
end S314

namespace S315
jointRefinedBlock% 315 from S314.output
end S315

namespace S316
jointRefinedBlock% 316 from S315.output
end S316

namespace S317
jointRefinedBlock% 317 from S316.output
end S317

namespace S318
jointRefinedBlock% 318 from S317.output
end S318

namespace S319
jointRefinedBlock% 319 from S318.output
end S319

theorem end320 : S319.output=anchor320 := rfl

end LegendreP2.Joint.Packed.Refined
