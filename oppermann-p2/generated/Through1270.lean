import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1268
import FiveCheckpoint1270
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1270

def initial : PackedState := FiveCheckpoint1268.packed
def ending : PackedState := FiveCheckpoint1270.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1268 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1268.bin"
def caps1269 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1269.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1268 => caps1268.check s
  | 1269 => caps1269.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1268 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1270
