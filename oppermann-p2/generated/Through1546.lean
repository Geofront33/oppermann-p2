import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1544
import FiveCheckpoint1546
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1546

def initial : PackedState := FiveCheckpoint1544.packed
def ending : PackedState := FiveCheckpoint1546.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1544 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1544.bin"
def caps1545 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1545.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1544 => caps1544.check s
  | 1545 => caps1545.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1544 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1546
