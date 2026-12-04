import OppermannP2.HalfGreavesInitial53High5

namespace OppermannP2.HalfGreaves.Reduced.Initial53

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (387390352952, 190408358496) = (391335102780, 204069893843) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 3200 (0,0) = (391335102780, 204069893843) :=
  @joinHigh rowCost 768 128 3072 (0,0) (387390352952, 190408358496) (391335102780, 204069893843) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (391335102780, 204069893843) = (396569323496, 218403906875) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 3328 (0,0) = (396569323496, 218403906875) :=
  @joinHigh rowCost 640 128 3200 (0,0) (391335102780, 204069893843) (396569323496, 218403906875) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (396569323496, 218403906875) = (399805518305, 233427831190) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 3456 (0,0) = (399805518305, 233427831190) :=
  @joinHigh rowCost 512 128 3328 (0,0) (396569323496, 218403906875) (399805518305, 233427831190) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (399805518305, 233427831190) = (404781475701, 249201683268) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 3584 (0,0) = (404781475701, 249201683268) :=
  @joinHigh rowCost 384 128 3456 (0,0) (399805518305, 233427831190) (404781475701, 249201683268) throughHigh512 high384

end OppermannP2.HalfGreaves.Reduced.Initial53
