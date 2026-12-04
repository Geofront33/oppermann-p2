import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1132
import FiveCheckpoint1134
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1134

def initial : PackedState := FiveCheckpoint1132.packed
def ending : PackedState := FiveCheckpoint1134.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1132 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1132.bin"
def caps1133 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1133.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1132 => caps1132.check s
  | 1133 => caps1133.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1132 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1134
