import OppermannP2.HalfGreavesFourthHigh6

namespace OppermannP2.HalfGreaves.Reduced.Fourth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (369646261546, 198819369539) = (372838852691, 211411495107) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 3712 (0,0) = (372838852691, 211411495107) :=
  @joinHigh rowCost 896 128 3584 (0,0) (369646261546, 198819369539) (372838852691, 211411495107) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (372838852691, 211411495107) = (376151874763, 224543900563) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 3840 (0,0) = (376151874763, 224543900563) :=
  @joinHigh rowCost 768 128 3712 (0,0) (372838852691, 211411495107) (376151874763, 224543900563) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (376151874763, 224543900563) = (379806515306, 238299733078) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 3968 (0,0) = (379806515306, 238299733078) :=
  @joinHigh rowCost 640 128 3840 (0,0) (376151874763, 224543900563) (379806515306, 238299733078) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (379806515306, 238299733078) = (382360800071, 252671659782) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 4096 (0,0) = (382360800071, 252671659782) :=
  @joinHigh rowCost 512 128 3968 (0,0) (379806515306, 238299733078) (382360800071, 252671659782) throughHigh640 high512

end OppermannP2.HalfGreaves.Reduced.Fourth
