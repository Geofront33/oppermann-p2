import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1314
import FiveCheckpoint1316
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1316

def initial : PackedState := FiveCheckpoint1314.packed
def ending : PackedState := FiveCheckpoint1316.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1314 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1314.bin"
def caps1315 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1315.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1314 => caps1314.check s
  | 1315 => caps1315.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1314 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1316
