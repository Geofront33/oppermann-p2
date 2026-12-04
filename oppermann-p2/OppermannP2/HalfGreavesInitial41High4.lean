import OppermannP2.HalfGreavesInitial41High3

namespace OppermannP2.HalfGreaves.Reduced.Initial41

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (456169127407, 179303990760) = (462909993189, 198066715006) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 2176 (0,0) = (462909993189, 198066715006) :=
  @joinHigh rowCost 256 128 2048 (0,0) (456169127407, 179303990760) (462909993189, 198066715006) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (462909993189, 198066715006) = (469051564789, 217903162854) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 2304 (0,0) = (469051564789, 217903162854) :=
  @joinHigh rowCost 128 128 2176 (0,0) (462909993189, 198066715006) (469051564789, 217903162854) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (469051564789, 217903162854) = (474702789696, 238883672826) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 2432 (0,0) = (474702789696, 238883672826) :=
  @joinHigh rowCost 0 128 2304 (0,0) (469051564789, 217903162854) (474702789696, 238883672826) throughHigh128 high0

end OppermannP2.HalfGreaves.Reduced.Initial41
