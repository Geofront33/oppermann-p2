module

public import LegendreP2.JointRefinedAnchor20
public import LegendreP2.JointRefinedAnchor21

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S320
jointRefinedBlock% 320 from anchor320
end S320

namespace S321
jointRefinedBlock% 321 from S320.output
end S321

namespace S322
jointRefinedBlock% 322 from S321.output
end S322

namespace S323
jointRefinedBlock% 323 from S322.output
end S323

namespace S324
jointRefinedBlock% 324 from S323.output
end S324

namespace S325
jointRefinedBlock% 325 from S324.output
end S325

namespace S326
jointRefinedBlock% 326 from S325.output
end S326

namespace S327
jointRefinedBlock% 327 from S326.output
end S327

namespace S328
jointRefinedBlock% 328 from S327.output
end S328

namespace S329
jointRefinedBlock% 329 from S328.output
end S329

namespace S330
jointRefinedBlock% 330 from S329.output
end S330

namespace S331
jointRefinedBlock% 331 from S330.output
end S331

namespace S332
jointRefinedBlock% 332 from S331.output
end S332

namespace S333
jointRefinedBlock% 333 from S332.output
end S333

namespace S334
jointRefinedBlock% 334 from S333.output
end S334

namespace S335
jointRefinedBlock% 335 from S334.output
end S335

theorem end336 : S335.output=anchor336 := rfl

end LegendreP2.Joint.Packed.Refined
