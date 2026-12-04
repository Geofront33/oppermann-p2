import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1556
import FiveCheckpoint1558
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1558

def initial : PackedState := FiveCheckpoint1556.packed
def ending : PackedState := FiveCheckpoint1558.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1556 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1556.bin"
def caps1557 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1557.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1556 => caps1556.check s
  | 1557 => caps1557.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1556 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1558
