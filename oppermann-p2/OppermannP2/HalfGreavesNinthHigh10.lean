import OppermannP2.HalfGreavesNinthHigh9

namespace OppermannP2.HalfGreaves.Reduced.Ninth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (359632542304, 307404220649) = (363323238255, 323473088147) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 5248 (0,0) = (363323238255, 323473088147) :=
  @joinHigh rowCost 0 128 5120 (0,0) (359632542304, 307404220649) (363323238255, 323473088147) throughHigh128 high0

end OppermannP2.HalfGreaves.Reduced.Ninth
