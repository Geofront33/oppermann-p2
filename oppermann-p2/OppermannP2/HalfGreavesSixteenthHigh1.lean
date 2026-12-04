import OppermannP2.HalfGreavesSixteenthHigh0

namespace OppermannP2.HalfGreaves.Reduced.Sixteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (175835301484, 7749588321) = (188643757259, 10592993398) := by decide +kernel

theorem throughHigh5504 : highAcc rowCost 5504 640 (0,0) = (188643757259, 10592993398) :=
  @joinHigh rowCost 5504 128 512 (0,0) (175835301484, 7749588321) (188643757259, 10592993398) throughHigh5632 high5504

set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (188643757259, 10592993398) = (203678541788, 13631306208) := by decide +kernel

theorem throughHigh5376 : highAcc rowCost 5376 768 (0,0) = (203678541788, 13631306208) :=
  @joinHigh rowCost 5376 128 640 (0,0) (188643757259, 10592993398) (203678541788, 13631306208) throughHigh5504 high5376

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (203678541788, 13631306208) = (210979299470, 16872943367) := by decide +kernel

theorem throughHigh5248 : highAcc rowCost 5248 896 (0,0) = (210979299470, 16872943367) :=
  @joinHigh rowCost 5248 128 768 (0,0) (203678541788, 13631306208) (210979299470, 16872943367) throughHigh5376 high5248

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (210979299470, 16872943367) = (221036490833, 20335576248) := by decide +kernel

theorem throughHigh5120 : highAcc rowCost 5120 1024 (0,0) = (221036490833, 20335576248) :=
  @joinHigh rowCost 5120 128 896 (0,0) (210979299470, 16872943367) (221036490833, 20335576248) throughHigh5248 high5120

end OppermannP2.HalfGreaves.Reduced.Sixteenth
