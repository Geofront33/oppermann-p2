import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1266
import FiveCheckpoint1268
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1268

def initial : PackedState := FiveCheckpoint1266.packed
def ending : PackedState := FiveCheckpoint1268.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1266 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1266.bin"
def caps1267 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1267.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1266 => caps1266.check s
  | 1267 => caps1267.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1266 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1268
