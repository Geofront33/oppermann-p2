import OppermannP2.HalfGreavesInitial49Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Initial49

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (0, 0) = (184438982526, 2436156999) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 128 (0,0) = (184438982526, 2436156999) :=
  high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (184438982526, 2436156999) = (195776224055, 6523203885) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 256 (0,0) = (195776224055, 6523203885) :=
  @joinHigh rowCost 3200 128 128 (0,0) (184438982526, 2436156999) (195776224055, 6523203885) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (195776224055, 6523203885) = (215043556017, 10969671264) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 384 (0,0) = (215043556017, 10969671264) :=
  @joinHigh rowCost 3072 128 256 (0,0) (195776224055, 6523203885) (215043556017, 10969671264) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (215043556017, 10969671264) = (251193287834, 16049908629) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 512 (0,0) = (251193287834, 16049908629) :=
  @joinHigh rowCost 2944 128 384 (0,0) (215043556017, 10969671264) (251193287834, 16049908629) throughHigh3072 high2944

end OppermannP2.HalfGreaves.Reduced.Initial49
