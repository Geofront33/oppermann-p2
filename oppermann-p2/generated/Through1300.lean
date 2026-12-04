import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1298
import FiveCheckpoint1300
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1300

def initial : PackedState := FiveCheckpoint1298.packed
def ending : PackedState := FiveCheckpoint1300.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1298 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1298.bin"
def caps1299 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1299.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1298 => caps1298.check s
  | 1299 => caps1299.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1298 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1300
