import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1096
import FiveCheckpoint1098
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1098

def initial : PackedState := FiveCheckpoint1096.packed
def ending : PackedState := FiveCheckpoint1098.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1096 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1096.bin"
def caps1097 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1097.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1096 => caps1096.check s
  | 1097 => caps1097.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1096 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1098
