import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1102
import FiveCheckpoint1104
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1104

def initial : PackedState := FiveCheckpoint1102.packed
def ending : PackedState := FiveCheckpoint1104.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1102 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1102.bin"
def caps1103 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1103.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1102 => caps1102.check s
  | 1103 => caps1103.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1102 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1104
