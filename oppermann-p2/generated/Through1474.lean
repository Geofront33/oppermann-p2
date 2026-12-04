import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1472
import FiveCheckpoint1474
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1474

def initial : PackedState := FiveCheckpoint1472.packed
def ending : PackedState := FiveCheckpoint1474.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1472 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1472.bin"
def caps1473 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1473.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1472 => caps1472.check s
  | 1473 => caps1473.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1472 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1474
