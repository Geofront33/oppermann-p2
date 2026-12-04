import OppermannP2.HalfGreavesTwelfthHigh0

namespace OppermannP2.HalfGreaves.Reduced.Twelfth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (186491986422, 8735387389) = (200076712244, 11947301598) := by decide +kernel

theorem throughHigh4992 : highAcc rowCost 4992 640 (0,0) = (200076712244, 11947301598) :=
  @joinHigh rowCost 4992 128 512 (0,0) (186491986422, 8735387389) (200076712244, 11947301598) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (200076712244, 11947301598) = (216022695836, 15382859653) := by decide +kernel

theorem throughHigh4864 : highAcc rowCost 4864 768 (0,0) = (216022695836, 15382859653) :=
  @joinHigh rowCost 4864 128 640 (0,0) (200076712244, 11947301598) (216022695836, 15382859653) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (216022695836, 15382859653) = (223765923681, 19052129863) := by decide +kernel

theorem throughHigh4736 : highAcc rowCost 4736 896 (0,0) = (223765923681, 19052129863) :=
  @joinHigh rowCost 4736 128 768 (0,0) (216022695836, 15382859653) (223765923681, 19052129863) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (223765923681, 19052129863) = (234432641793, 22975771889) := by decide +kernel

theorem throughHigh4608 : highAcc rowCost 4608 1024 (0,0) = (234432641793, 22975771889) :=
  @joinHigh rowCost 4608 128 896 (0,0) (223765923681, 19052129863) (234432641793, 22975771889) throughHigh4736 high4608

end OppermannP2.HalfGreaves.Reduced.Twelfth
