import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1574
import FiveCheckpoint1576
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1576

def initial : PackedState := FiveCheckpoint1574.packed
def ending : PackedState := FiveCheckpoint1576.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1574 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1574.bin"
def caps1575 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1575.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1574 => caps1574.check s
  | 1575 => caps1575.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1574 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1576
