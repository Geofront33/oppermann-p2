import OppermannP2.HalfGreavesThirteenthHigh5

namespace OppermannP2.HalfGreaves.Reduced.Thirteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (304006868702, 109737566521) = (306266646096, 116918183557) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 3200 (0,0) = (306266646096, 116918183557) :=
  @joinHigh rowCost 2560 128 3072 (0,0) (304006868702, 109737566521) (306266646096, 116918183557) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (306266646096, 116918183557) = (308423154722, 124325024144) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 3328 (0,0) = (308423154722, 124325024144) :=
  @joinHigh rowCost 2432 128 3200 (0,0) (306266646096, 116918183557) (308423154722, 124325024144) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (308423154722, 124325024144) = (310483929628, 131967018601) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 3456 (0,0) = (310483929628, 131967018601) :=
  @joinHigh rowCost 2304 128 3328 (0,0) (308423154722, 124325024144) (310483929628, 131967018601) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (310483929628, 131967018601) = (312452052630, 139853370942) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 3584 (0,0) = (312452052630, 139853370942) :=
  @joinHigh rowCost 2176 128 3456 (0,0) (310483929628, 131967018601) (312452052630, 139853370942) throughHigh2304 high2176

end OppermannP2.HalfGreaves.Reduced.Thirteenth
