import OppermannP2.HalfGreavesFifteenthHigh1

namespace OppermannP2.HalfGreaves.Reduced.Fifteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (224239918237, 20951200046) = (230095837315, 24698329235) := by decide +kernel

theorem throughHigh4864 : highAcc rowCost 4864 1152 (0,0) = (230095837315, 24698329235) :=
  @joinHigh rowCost 4864 128 1024 (0,0) (224239918237, 20951200046) (230095837315, 24698329235) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (230095837315, 24698329235) = (235801085878, 28609208200) := by decide +kernel

theorem throughHigh4736 : highAcc rowCost 4736 1280 (0,0) = (235801085878, 28609208200) :=
  @joinHigh rowCost 4736 128 1152 (0,0) (230095837315, 24698329235) (235801085878, 28609208200) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (235801085878, 28609208200) = (243441913936, 32701735402) := by decide +kernel

theorem throughHigh4608 : highAcc rowCost 4608 1408 (0,0) = (243441913936, 32701735402) :=
  @joinHigh rowCost 4608 128 1280 (0,0) (235801085878, 28609208200) (243441913936, 32701735402) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (243441913936, 32701735402) = (250167427061, 36991698481) := by decide +kernel

theorem throughHigh4480 : highAcc rowCost 4480 1536 (0,0) = (250167427061, 36991698481) :=
  @joinHigh rowCost 4480 128 1408 (0,0) (243441913936, 32701735402) (250167427061, 36991698481) throughHigh4608 high4480

end OppermannP2.HalfGreaves.Reduced.Fifteenth
