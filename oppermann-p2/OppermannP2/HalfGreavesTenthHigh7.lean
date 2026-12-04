import OppermannP2.HalfGreavesTenthHigh6

namespace OppermannP2.HalfGreaves.Reduced.Tenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (327098242597, 155954088124) = (329063609061, 165197380277) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 3712 (0,0) = (329063609061, 165197380277) :=
  @joinHigh rowCost 1664 128 3584 (0,0) (327098242597, 155954088124) (329063609061, 165197380277) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (329063609061, 165197380277) = (330942798790, 174764354248) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 3840 (0,0) = (330942798790, 174764354248) :=
  @joinHigh rowCost 1536 128 3712 (0,0) (329063609061, 165197380277) (330942798790, 174764354248) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (330942798790, 174764354248) = (332903086185, 184672589944) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 3968 (0,0) = (332903086185, 184672589944) :=
  @joinHigh rowCost 1408 128 3840 (0,0) (330942798790, 174764354248) (332903086185, 184672589944) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (332903086185, 184672589944) = (335822430766, 194959741501) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 4096 (0,0) = (335822430766, 194959741501) :=
  @joinHigh rowCost 1280 128 3968 (0,0) (332903086185, 184672589944) (335822430766, 194959741501) throughHigh1408 high1280

end OppermannP2.HalfGreaves.Reduced.Tenth
