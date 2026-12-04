import OppermannP2.HalfGreavesFifthHigh0

namespace OppermannP2.HalfGreaves.Reduced.Fifth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (208618154303, 10978262843) = (223814627256, 15032835055) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 640 (0,0) = (223814627256, 15032835055) :=
  @joinHigh rowCost 4096 128 512 (0,0) (208618154303, 10978262843) (223814627256, 15032835055) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (223814627256, 15032835055) = (241652507206, 19378982776) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 768 (0,0) = (241652507206, 19378982776) :=
  @joinHigh rowCost 3968 128 640 (0,0) (223814627256, 15032835055) (241652507206, 19378982776) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (241652507206, 19378982776) = (250314423100, 24030974415) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 896 (0,0) = (250314423100, 24030974415) :=
  @joinHigh rowCost 3840 128 768 (0,0) (241652507206, 19378982776) (250314423100, 24030974415) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (250314423100, 24030974415) = (262246684039, 29016835245) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 1024 (0,0) = (262246684039, 29016835245) :=
  @joinHigh rowCost 3712 128 896 (0,0) (250314423100, 24030974415) (262246684039, 29016835245) throughHigh3840 high3712

end OppermannP2.HalfGreaves.Reduced.Fifth
