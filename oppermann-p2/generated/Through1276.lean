import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1274
import FiveCheckpoint1276
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1276

def initial : PackedState := FiveCheckpoint1274.packed
def ending : PackedState := FiveCheckpoint1276.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1274 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1274.bin"
def caps1275 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1275.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1274 => caps1274.check s
  | 1275 => caps1275.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1274 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1276
