import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1494
import FiveCheckpoint1496
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1496

def initial : PackedState := FiveCheckpoint1494.packed
def ending : PackedState := FiveCheckpoint1496.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1494 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1494.bin"
def caps1495 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1495.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1494 => caps1494.check s
  | 1495 => caps1495.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1494 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1496
