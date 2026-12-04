import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1224
import FiveCheckpoint1226
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1226

def initial : PackedState := FiveCheckpoint1224.packed
def ending : PackedState := FiveCheckpoint1226.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1224 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1224.bin"
def caps1225 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1225.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1224 => caps1224.check s
  | 1225 => caps1225.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1224 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1226
