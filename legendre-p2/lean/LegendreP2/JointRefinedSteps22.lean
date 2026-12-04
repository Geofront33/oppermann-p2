module

public import LegendreP2.JointRefinedAnchor22
public import LegendreP2.JointRefinedAnchor23

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S352
jointRefinedBlock% 352 from anchor352
end S352

namespace S353
jointRefinedBlock% 353 from S352.output
end S353

namespace S354
jointRefinedBlock% 354 from S353.output
end S354

namespace S355
jointRefinedBlock% 355 from S354.output
end S355

namespace S356
jointRefinedBlock% 356 from S355.output
end S356

namespace S357
jointRefinedBlock% 357 from S356.output
end S357

namespace S358
jointRefinedBlock% 358 from S357.output
end S358

namespace S359
jointRefinedBlock% 359 from S358.output
end S359

namespace S360
jointRefinedBlock% 360 from S359.output
end S360

namespace S361
jointRefinedBlock% 361 from S360.output
end S361

namespace S362
jointRefinedBlock% 362 from S361.output
end S362

namespace S363
jointRefinedBlock% 363 from S362.output
end S363

namespace S364
jointRefinedBlock% 364 from S363.output
end S364

namespace S365
jointRefinedBlock% 365 from S364.output
end S365

namespace S366
jointRefinedBlock% 366 from S365.output
end S366

namespace S367
jointRefinedBlock% 367 from S366.output
end S367

theorem end368 : S367.output=anchor368 := rfl

end LegendreP2.Joint.Packed.Refined
