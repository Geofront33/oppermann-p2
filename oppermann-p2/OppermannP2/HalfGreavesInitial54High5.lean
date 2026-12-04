import OppermannP2.HalfGreavesInitial54High4

namespace OppermannP2.HalfGreaves.Reduced.Initial54

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (364288065078, 135459336517) = (367860838277, 146389100633) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 2688 (0,0) = (367860838277, 146389100633) :=
  @joinHigh rowCost 1408 128 2560 (0,0) (364288065078, 135459336517) (367860838277, 146389100633) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (367860838277, 146389100633) = (371143877246, 157760836127) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 2816 (0,0) = (371143877246, 157760836127) :=
  @joinHigh rowCost 1280 128 2688 (0,0) (367860838277, 146389100633) (371143877246, 157760836127) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (371143877246, 157760836127) = (375648383870, 169609966263) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 2944 (0,0) = (375648383870, 169609966263) :=
  @joinHigh rowCost 1152 128 2816 (0,0) (371143877246, 157760836127) (375648383870, 169609966263) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (375648383870, 169609966263) = (380237929546, 182017076896) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 3072 (0,0) = (380237929546, 182017076896) :=
  @joinHigh rowCost 1024 128 2944 (0,0) (375648383870, 169609966263) (380237929546, 182017076896) throughHigh1152 high1024

end OppermannP2.HalfGreaves.Reduced.Initial54
