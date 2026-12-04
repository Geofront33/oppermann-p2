import OppermannP2.HalfGreavesTenthHigh7

namespace OppermannP2.HalfGreaves.Reduced.Tenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (335822430766, 194959741501) = (337634440592, 205652137833) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 4224 (0,0) = (337634440592, 205652137833) :=
  @joinHigh rowCost 1152 128 4096 (0,0) (335822430766, 194959741501) (337634440592, 205652137833) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (337634440592, 205652137833) = (340211185516, 216763986246) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 4352 (0,0) = (340211185516, 216763986246) :=
  @joinHigh rowCost 1024 128 4224 (0,0) (337634440592, 205652137833) (340211185516, 216763986246) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (340211185516, 216763986246) = (342370201405, 228340115975) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 4480 (0,0) = (342370201405, 228340115975) :=
  @joinHigh rowCost 896 128 4352 (0,0) (340211185516, 216763986246) (342370201405, 228340115975) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (342370201405, 228340115975) = (344556965650, 240391266794) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 4608 (0,0) = (344556965650, 240391266794) :=
  @joinHigh rowCost 768 128 4480 (0,0) (342370201405, 228340115975) (344556965650, 240391266794) throughHigh896 high768

end OppermannP2.HalfGreaves.Reduced.Tenth
