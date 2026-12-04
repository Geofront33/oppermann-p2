module

public import LegendreP2.JointRefinedAnchor21
public import LegendreP2.JointRefinedAnchor22

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace S336
jointRefinedBlock% 336 from anchor336
end S336

namespace S337
jointRefinedBlock% 337 from S336.output
end S337

namespace S338
jointRefinedBlock% 338 from S337.output
end S338

namespace S339
jointRefinedBlock% 339 from S338.output
end S339

namespace S340
jointRefinedBlock% 340 from S339.output
end S340

namespace S341
jointRefinedBlock% 341 from S340.output
end S341

namespace S342
jointRefinedBlock% 342 from S341.output
end S342

namespace S343
jointRefinedBlock% 343 from S342.output
end S343

namespace S344
jointRefinedBlock% 344 from S343.output
end S344

namespace S345
jointRefinedBlock% 345 from S344.output
end S345

namespace S346
jointRefinedBlock% 346 from S345.output
end S346

namespace S347
jointRefinedBlock% 347 from S346.output
end S347

namespace S348
jointRefinedBlock% 348 from S347.output
end S348

namespace S349
jointRefinedBlock% 349 from S348.output
end S349

namespace S350
jointRefinedBlock% 350 from S349.output
end S350

namespace S351
jointRefinedBlock% 351 from S350.output
end S351

theorem end352 : S351.output=anchor352 := rfl

end LegendreP2.Joint.Packed.Refined
