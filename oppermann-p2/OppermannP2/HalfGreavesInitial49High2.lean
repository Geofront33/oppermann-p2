import OppermannP2.HalfGreavesInitial49High1

namespace OppermannP2.HalfGreaves.Reduced.Initial49

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (315766415476, 42835909471) = (324012505606, 50718839320) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 1152 (0,0) = (324012505606, 50718839320) :=
  @joinHigh rowCost 2304 128 1024 (0,0) (315766415476, 42835909471) (324012505606, 50718839320) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (324012505606, 50718839320) = (332046427052, 59015081091) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 1280 (0,0) = (332046427052, 59015081091) :=
  @joinHigh rowCost 2176 128 1152 (0,0) (324012505606, 50718839320) (332046427052, 59015081091) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (332046427052, 59015081091) = (342805960440, 67772569374) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 1408 (0,0) = (342805960440, 67772569374) :=
  @joinHigh rowCost 2048 128 1280 (0,0) (332046427052, 59015081091) (342805960440, 67772569374) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (342805960440, 67772569374) = (352276580963, 77036245218) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 1536 (0,0) = (352276580963, 77036245218) :=
  @joinHigh rowCost 1920 128 1408 (0,0) (342805960440, 67772569374) (352276580963, 77036245218) throughHigh2048 high1920

end OppermannP2.HalfGreaves.Reduced.Initial49
