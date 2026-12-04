import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1070
import FiveCheckpoint1072
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1072

def initial : PackedState := FiveCheckpoint1070.packed
def ending : PackedState := FiveCheckpoint1072.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1070 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1070.bin"
def caps1071 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1071.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1070 => caps1070.check s
  | 1071 => caps1071.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1070 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1072
