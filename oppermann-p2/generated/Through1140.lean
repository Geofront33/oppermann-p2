import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1138
import FiveCheckpoint1140
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1140

def initial : PackedState := FiveCheckpoint1138.packed
def ending : PackedState := FiveCheckpoint1140.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1138 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1138.bin"
def caps1139 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1139.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1138 => caps1138.check s
  | 1139 => caps1139.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1138 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1140
