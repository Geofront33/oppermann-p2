import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1080
import FiveCheckpoint1082
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1082

def initial : PackedState := FiveCheckpoint1080.packed
def ending : PackedState := FiveCheckpoint1082.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1080 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1080.bin"
def caps1081 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1081.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1080 => caps1080.check s
  | 1081 => caps1081.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1080 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1082
