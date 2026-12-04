import OppermannP2.HalfGreavesFifteenthHigh4

namespace OppermannP2.HalfGreaves.Reduced.Fifteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (285095007452, 77873713343) = (287891090826, 83781471750) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 2688 (0,0) = (287891090826, 83781471750) :=
  @joinHigh rowCost 3328 128 2560 (0,0) (285095007452, 77873713343) (287891090826, 83781471750) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (287891090826, 83781471750) = (290460425671, 89870154253) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 2816 (0,0) = (290460425671, 89870154253) :=
  @joinHigh rowCost 3200 128 2688 (0,0) (287891090826, 83781471750) (290460425671, 89870154253) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (290460425671, 89870154253) = (292899404875, 96143622229) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 2944 (0,0) = (292899404875, 96143622229) :=
  @joinHigh rowCost 3072 128 2816 (0,0) (290460425671, 89870154253) (292899404875, 96143622229) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (292899404875, 96143622229) = (295195075407, 102606776298) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 3072 (0,0) = (295195075407, 102606776298) :=
  @joinHigh rowCost 2944 128 2944 (0,0) (292899404875, 96143622229) (295195075407, 102606776298) throughHigh3072 high2944

end OppermannP2.HalfGreaves.Reduced.Fifteenth
