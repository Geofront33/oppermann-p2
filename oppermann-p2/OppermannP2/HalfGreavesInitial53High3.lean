import OppermannP2.HalfGreavesInitial53High2

namespace OppermannP2.HalfGreaves.Reduced.Initial53

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (325689669192, 64989101327) = (333375170864, 73125836051) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 1664 (0,0) = (333375170864, 73125836051) :=
  @joinHigh rowCost 2304 128 1536 (0,0) (325689669192, 64989101327) (333375170864, 73125836051) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (333375170864, 73125836051) = (340794849187, 81663646388) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 1792 (0,0) = (340794849187, 81663646388) :=
  @joinHigh rowCost 2176 128 1664 (0,0) (333375170864, 73125836051) (340794849187, 81663646388) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (340794849187, 81663646388) = (347064066189, 90596978401) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 1920 (0,0) = (347064066189, 90596978401) :=
  @joinHigh rowCost 2048 128 1792 (0,0) (340794849187, 81663646388) (347064066189, 90596978401) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (347064066189, 90596978401) = (352885551390, 99933646678) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 2048 (0,0) = (352885551390, 99933646678) :=
  @joinHigh rowCost 1920 128 1920 (0,0) (347064066189, 90596978401) (352885551390, 99933646678) throughHigh2048 high1920

end OppermannP2.HalfGreaves.Reduced.Initial53
