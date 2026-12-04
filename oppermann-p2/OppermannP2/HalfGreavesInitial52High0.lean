import OppermannP2.HalfGreavesInitial52Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Initial52

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (0, 0) = (173798271996, 2161542060) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 128 (0,0) = (173798271996, 2161542060) :=
  high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (173798271996, 2161542060) = (184481441898, 5783962006) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 256 (0,0) = (184481441898, 5783962006) :=
  @joinHigh rowCost 3584 128 128 (0,0) (173798271996, 2161542060) (184481441898, 5783962006) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (184481441898, 5783962006) = (202637197017, 9719889054) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 384 (0,0) = (202637197017, 9719889054) :=
  @joinHigh rowCost 3456 128 256 (0,0) (184481441898, 5783962006) (202637197017, 9719889054) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (202637197017, 9719889054) = (236701367382, 14210797311) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 512 (0,0) = (236701367382, 14210797311) :=
  @joinHigh rowCost 3328 128 384 (0,0) (202637197017, 9719889054) (236701367382, 14210797311) throughHigh3456 high3328

end OppermannP2.HalfGreaves.Reduced.Initial52
