import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1338
import FiveCheckpoint1340
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1340

def initial : PackedState := FiveCheckpoint1338.packed
def ending : PackedState := FiveCheckpoint1340.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1338 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1338.bin"
def caps1339 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1339.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1338 => caps1338.check s
  | 1339 => caps1339.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1338 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1340
