import OppermannP2.HalfGreavesFifteenthHigh0

namespace OppermannP2.HalfGreaves.Reduced.Fifteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (178383639186, 7979770220) = (191377724755, 10909114623) := by decide +kernel

theorem throughHigh5376 : highAcc rowCost 5376 640 (0,0) = (191377724755, 10909114623) :=
  @joinHigh rowCost 5376 128 512 (0,0) (178383639186, 7979770220) (191377724755, 10909114623) throughHigh5504 high5376

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (191377724755, 10909114623) = (206630404712, 14040012714) := by decide +kernel

theorem throughHigh5248 : highAcc rowCost 5248 768 (0,0) = (206630404712, 14040012714) :=
  @joinHigh rowCost 5248 128 640 (0,0) (191377724755, 10909114623) (206630404712, 14040012714) throughHigh5376 high5248

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (206630404712, 14040012714) = (214036970477, 17381256053) := by decide +kernel

theorem throughHigh5120 : highAcc rowCost 5120 896 (0,0) = (214036970477, 17381256053) :=
  @joinHigh rowCost 5120 128 768 (0,0) (206630404712, 14040012714) (214036970477, 17381256053) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (214036970477, 17381256053) = (224239918237, 20951200046) := by decide +kernel

theorem throughHigh4992 : highAcc rowCost 4992 1024 (0,0) = (224239918237, 20951200046) :=
  @joinHigh rowCost 4992 128 896 (0,0) (214036970477, 17381256053) (224239918237, 20951200046) throughHigh5120 high4992

end OppermannP2.HalfGreaves.Reduced.Fifteenth
