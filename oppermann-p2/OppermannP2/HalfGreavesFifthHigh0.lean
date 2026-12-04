import OppermannP2.HalfGreavesFifthData
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Fifth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (0, 0) = (153178138030, 1676615540) := by decide +kernel

theorem throughHigh4608 : highAcc rowCost 4608 128 (0,0) = (153178138030, 1676615540) :=
  high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (153178138030, 1676615540) = (162593813198, 4480517453) := by decide +kernel

theorem throughHigh4480 : highAcc rowCost 4480 256 (0,0) = (162593813198, 4480517453) :=
  @joinHigh rowCost 4480 128 128 (0,0) (153178138030, 1676615540) (162593813198, 4480517453) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (162593813198, 4480517453) = (178595495676, 7519575719) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 384 (0,0) = (178595495676, 7519575719) :=
  @joinHigh rowCost 4352 128 256 (0,0) (162593813198, 4480517453) (178595495676, 7519575719) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (178595495676, 7519575719) = (208618154303, 10978262843) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 512 (0,0) = (208618154303, 10978262843) :=
  @joinHigh rowCost 4224 128 384 (0,0) (178595495676, 7519575719) (208618154303, 10978262843) throughHigh4352 high4224

end OppermannP2.HalfGreaves.Reduced.Fifth
