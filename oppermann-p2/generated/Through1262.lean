import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1260
import FiveCheckpoint1262
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1262

def initial : PackedState := FiveCheckpoint1260.packed
def ending : PackedState := FiveCheckpoint1262.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1260 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1260.bin"
def caps1261 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1261.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1260 => caps1260.check s
  | 1261 => caps1261.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1260 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1262
