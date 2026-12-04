import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1572
import FiveCheckpoint1574
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1574

def initial : PackedState := FiveCheckpoint1572.packed
def ending : PackedState := FiveCheckpoint1574.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1572 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1572.bin"
def caps1573 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1573.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1572 => caps1572.check s
  | 1573 => caps1573.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1572 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1574
