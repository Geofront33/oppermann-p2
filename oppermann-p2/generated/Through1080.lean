import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1078
import FiveCheckpoint1080
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1080

def initial : PackedState := FiveCheckpoint1078.packed
def ending : PackedState := FiveCheckpoint1080.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1078 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1078.bin"
def caps1079 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1079.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1078 => caps1078.check s
  | 1079 => caps1079.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1078 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1080
