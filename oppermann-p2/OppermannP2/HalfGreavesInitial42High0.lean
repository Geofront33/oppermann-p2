import OppermannP2.HalfGreavesInitial42Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Initial42

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (0, 0) = (215178812947, 3323115954) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 128 (0,0) = (215178812947, 3323115954) :=
  high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (215178812947, 3323115954) = (228405594731, 8915699553) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 256 (0,0) = (228405594731, 8915699553) :=
  @joinHigh rowCost 2304 128 128 (0,0) (215178812947, 3323115954) (228405594731, 8915699553) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (228405594731, 8915699553) = (250884148687, 15022918521) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 384 (0,0) = (250884148687, 15022918521) :=
  @joinHigh rowCost 2176 128 256 (0,0) (228405594731, 8915699553) (250884148687, 15022918521) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (250884148687, 15022918521) = (293058835806, 22028079944) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 512 (0,0) = (293058835806, 22028079944) :=
  @joinHigh rowCost 2048 128 384 (0,0) (250884148687, 15022918521) (293058835806, 22028079944) throughHigh2176 high2048

end OppermannP2.HalfGreaves.Reduced.Initial42
