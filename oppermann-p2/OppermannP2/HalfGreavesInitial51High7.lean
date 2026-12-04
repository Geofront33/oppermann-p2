import OppermannP2.HalfGreavesInitial51High6

namespace OppermannP2.HalfGreaves.Reduced.Initial51

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (420655259062, 275088815219) = (423799366370, 293860357090) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 3712 (0,0) = (423799366370, 293860357090) :=
  @joinHigh rowCost 0 128 3584 (0,0) (420655259062, 275088815219) (423799366370, 293860357090) throughHigh128 high0

end OppermannP2.HalfGreaves.Reduced.Initial51
