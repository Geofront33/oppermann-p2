import OppermannP2.HalfGreavesSixthHigh6

namespace OppermannP2.HalfGreaves.Reduced.Sixth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (357324719494, 182961648787) = (360410890935, 194360940945) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 3712 (0,0) = (360410890935, 194360940945) :=
  @joinHigh rowCost 1152 128 3584 (0,0) (357324719494, 182961648787) (360410890935, 194360940945) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (360410890935, 194360940945) = (363613478937, 206222880271) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 3840 (0,0) = (363613478937, 206222880271) :=
  @joinHigh rowCost 1024 128 3712 (0,0) (360410890935, 194360940945) (363613478937, 206222880271) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (363613478937, 206222880271) = (367146298129, 218618349077) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 3968 (0,0) = (367146298129, 218618349077) :=
  @joinHigh rowCost 896 128 3840 (0,0) (363613478937, 206222880271) (367146298129, 218618349077) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (367146298129, 218618349077) = (369615440068, 231535911734) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 4096 (0,0) = (369615440068, 231535911734) :=
  @joinHigh rowCost 768 128 3968 (0,0) (367146298129, 218618349077) (369615440068, 231535911734) throughHigh896 high768

end OppermannP2.HalfGreaves.Reduced.Sixth
