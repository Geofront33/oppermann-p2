import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1044
import FiveCheckpoint1046
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1046

def initial : PackedState := FiveCheckpoint1044.packed
def ending : PackedState := FiveCheckpoint1046.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1044 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1044.bin"
def caps1045 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1045.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1044 => caps1044.check s
  | 1045 => caps1045.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1044 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1046
