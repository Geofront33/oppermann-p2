import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1524
import FiveCheckpoint1526
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1526

def initial : PackedState := FiveCheckpoint1524.packed
def ending : PackedState := FiveCheckpoint1526.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1524 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1524.bin"
def caps1525 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1525.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1524 => caps1524.check s
  | 1525 => caps1525.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1524 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1526
