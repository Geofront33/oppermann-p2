import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1540
import FiveCheckpoint1542
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1542

def initial : PackedState := FiveCheckpoint1540.packed
def ending : PackedState := FiveCheckpoint1542.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1540 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1540.bin"
def caps1541 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1541.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1540 => caps1540.check s
  | 1541 => caps1541.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1540 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1542
