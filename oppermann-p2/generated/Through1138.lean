import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1136
import FiveCheckpoint1138
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1138

def initial : PackedState := FiveCheckpoint1136.packed
def ending : PackedState := FiveCheckpoint1138.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1136 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1136.bin"
def caps1137 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1137.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1136 => caps1136.check s
  | 1137 => caps1137.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1136 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1138
