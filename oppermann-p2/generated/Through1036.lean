import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1034
import FiveCheckpoint1036
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1036

def initial : PackedState := FiveCheckpoint1034.packed
def ending : PackedState := FiveCheckpoint1036.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1034 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1034.bin"
def caps1035 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1035.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1034 => caps1034.check s
  | 1035 => caps1035.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1034 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1036
