import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1046
import FiveCheckpoint1048
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1048

def initial : PackedState := FiveCheckpoint1046.packed
def ending : PackedState := FiveCheckpoint1048.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1046 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1046.bin"
def caps1047 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1047.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1046 => caps1046.check s
  | 1047 => caps1047.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1046 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1048
