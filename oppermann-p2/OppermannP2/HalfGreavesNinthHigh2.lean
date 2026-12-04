import OppermannP2.HalfGreavesNinthHigh1

namespace OppermannP2.HalfGreaves.Reduced.Ninth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (245596100926, 25308955588) = (252009726583, 29864849521) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 1152 (0,0) = (252009726583, 29864849521) :=
  @joinHigh rowCost 4096 128 1024 (0,0) (245596100926, 25308955588) (252009726583, 29864849521) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (252009726583, 29864849521) = (258258332152, 34628646121) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 1280 (0,0) = (258258332152, 34628646121) :=
  @joinHigh rowCost 3968 128 1152 (0,0) (252009726583, 29864849521) (258258332152, 34628646121) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (258258332152, 34628646121) = (266626858120, 39623294884) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 1408 (0,0) = (266626858120, 39623294884) :=
  @joinHigh rowCost 3840 128 1280 (0,0) (258258332152, 34628646121) (266626858120, 39623294884) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (266626858120, 39623294884) = (273992896305, 44869327211) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 1536 (0,0) = (273992896305, 44869327211) :=
  @joinHigh rowCost 3712 128 1408 (0,0) (266626858120, 39623294884) (273992896305, 44869327211) throughHigh3840 high3712

end OppermannP2.HalfGreaves.Reduced.Ninth
