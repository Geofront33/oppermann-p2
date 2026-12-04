import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1504
import FiveCheckpoint1506
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1506

def initial : PackedState := FiveCheckpoint1504.packed
def ending : PackedState := FiveCheckpoint1506.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1504 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1504.bin"
def caps1505 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1505.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1504 => caps1504.check s
  | 1505 => caps1505.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1504 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1506
