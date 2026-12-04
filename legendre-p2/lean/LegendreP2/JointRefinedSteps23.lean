module

public import LegendreP2.JointRefinedAnchor23
public import LegendreP2.JointRefinedAnchor24

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S368
jointRefinedBlock% 368 from anchor368
end S368

namespace S369
jointRefinedBlock% 369 from S368.output
end S369

namespace S370
jointRefinedBlock% 370 from S369.output
end S370

namespace S371
jointRefinedBlock% 371 from S370.output
end S371

namespace S372
jointRefinedBlock% 372 from S371.output
end S372

namespace S373
jointRefinedBlock% 373 from S372.output
end S373

namespace S374
jointRefinedBlock% 374 from S373.output
end S374

namespace S375
jointRefinedBlock% 375 from S374.output
end S375

namespace S376
jointRefinedBlock% 376 from S375.output
end S376

namespace S377
jointRefinedBlock% 377 from S376.output
end S377

namespace S378
jointRefinedBlock% 378 from S377.output
end S378

namespace S379
jointRefinedBlock% 379 from S378.output
end S379

namespace S380
jointRefinedBlock% 380 from S379.output
end S380

namespace S381
jointRefinedBlock% 381 from S380.output
end S381

namespace S382
jointRefinedBlock% 382 from S381.output
end S382

namespace S383
jointRefinedBlock% 383 from S382.output
end S383

theorem end384 : S383.output=anchor384 := rfl

end LegendreP2.Joint.Packed.Refined
