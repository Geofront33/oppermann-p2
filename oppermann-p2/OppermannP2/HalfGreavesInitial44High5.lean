import OppermannP2.HalfGreavesInitial44High4

namespace OppermannP2.HalfGreaves.Reduced.Initial44

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (447080807140, 219632049217) = (451465574249, 238756464885) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 2688 (0,0) = (451465574249, 238756464885) :=
  @joinHigh rowCost 128 128 2560 (0,0) (447080807140, 219632049217) (451465574249, 238756464885) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (451465574249, 238756464885) = (455494758438, 258918461177) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 2816 (0,0) = (455494758438, 258918461177) :=
  @joinHigh rowCost 0 128 2688 (0,0) (451465574249, 238756464885) (455494758438, 258918461177) throughHigh128 high0

end OppermannP2.HalfGreaves.Reduced.Initial44
