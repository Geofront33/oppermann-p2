import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1358
import FiveCheckpoint1360
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1360

def initial : PackedState := FiveCheckpoint1358.packed
def ending : PackedState := FiveCheckpoint1360.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1358 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1358.bin"
def caps1359 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1359.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1358 => caps1358.check s
  | 1359 => caps1359.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1358 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1360
