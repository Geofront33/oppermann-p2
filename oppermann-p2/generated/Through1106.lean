import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1104
import FiveCheckpoint1106
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1106

def initial : PackedState := FiveCheckpoint1104.packed
def ending : PackedState := FiveCheckpoint1106.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1104 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1104.bin"
def caps1105 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1105.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1104 => caps1104.check s
  | 1105 => caps1105.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1104 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1106
