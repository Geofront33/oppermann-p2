import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1326
import FiveCheckpoint1328
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1328

def initial : PackedState := FiveCheckpoint1326.packed
def ending : PackedState := FiveCheckpoint1328.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1326 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1326.bin"
def caps1327 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1327.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1326 => caps1326.check s
  | 1327 => caps1327.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1326 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1328
