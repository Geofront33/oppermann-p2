import OppermannP2.HalfGreavesInitial41High1

namespace OppermannP2.HalfGreaves.Reduced.Initial41

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (377379374593, 62507809917) = (387234457920, 74248705434) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 1152 (0,0) = (387234457920, 74248705434) :=
  @joinHigh rowCost 1280 128 1024 (0,0) (377379374593, 62507809917) (387234457920, 74248705434) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (387234457920, 74248705434) = (396835973794, 86682664832) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 1280 (0,0) = (396835973794, 86682664832) :=
  @joinHigh rowCost 1152 128 1152 (0,0) (387234457920, 74248705434) (396835973794, 86682664832) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (396835973794, 86682664832) = (409694928330, 99895229407) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 1408 (0,0) = (409694928330, 99895229407) :=
  @joinHigh rowCost 1024 128 1280 (0,0) (396835973794, 86682664832) (409694928330, 99895229407) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (409694928330, 99895229407) = (421013474810, 113969973266) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 1536 (0,0) = (421013474810, 113969973266) :=
  @joinHigh rowCost 896 128 1408 (0,0) (409694928330, 99895229407) (421013474810, 113969973266) throughHigh1024 high896

end OppermannP2.HalfGreaves.Reduced.Initial41
