import OppermannP2.HalfGreavesFourteenthHigh8

namespace OppermannP2.HalfGreaves.Reduced.Fourteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (324288908847, 205598843230) = (326575878293, 215931498683) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 4736 (0,0) = (326575878293, 215931498683) :=
  @joinHigh rowCost 1152 128 4608 (0,0) (324288908847, 205598843230) (326575878293, 215931498683) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (326575878293, 215931498683) = (328306943978, 226666946428) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 4864 (0,0) = (328306943978, 226666946428) :=
  @joinHigh rowCost 1024 128 4736 (0,0) (326575878293, 215931498683) (328306943978, 226666946428) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (328306943978, 226666946428) = (330436781784, 237829289826) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 4992 (0,0) = (330436781784, 237829289826) :=
  @joinHigh rowCost 896 128 4864 (0,0) (328306943978, 226666946428) (330436781784, 237829289826) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (330436781784, 237829289826) = (332219222408, 249459600106) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 5120 (0,0) = (332219222408, 249459600106) :=
  @joinHigh rowCost 768 128 4992 (0,0) (330436781784, 237829289826) (332219222408, 249459600106) throughHigh896 high768

end OppermannP2.HalfGreaves.Reduced.Fourteenth
