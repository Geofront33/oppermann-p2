import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1288
import FiveCheckpoint1290
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1290

def initial : PackedState := FiveCheckpoint1288.packed
def ending : PackedState := FiveCheckpoint1290.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1288 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1288.bin"
def caps1289 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1289.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1288 => caps1288.check s
  | 1289 => caps1289.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1288 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1290
