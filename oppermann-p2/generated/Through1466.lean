import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1464
import FiveCheckpoint1466
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1466

def initial : PackedState := FiveCheckpoint1464.packed
def ending : PackedState := FiveCheckpoint1466.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1464 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1464.bin"
def caps1465 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1465.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1464 => caps1464.check s
  | 1465 => caps1465.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1464 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1466
