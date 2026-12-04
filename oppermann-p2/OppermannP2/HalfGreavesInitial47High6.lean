import OppermannP2.HalfGreavesInitial47High5

namespace OppermannP2.HalfGreaves.Reduced.Initial47

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (436844440563, 256013883059) = (441292775475, 275529669650) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 3200 (0,0) = (441292775475, 275529669650) :=
  @joinHigh rowCost 0 128 3072 (0,0) (436844440563, 256013883059) (441292775475, 275529669650) throughHigh128 high0

end OppermannP2.HalfGreaves.Reduced.Initial47
