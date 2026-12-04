import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1042
import FiveCheckpoint1044
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1044

def initial : PackedState := FiveCheckpoint1042.packed
def ending : PackedState := FiveCheckpoint1044.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1042 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1042.bin"
def caps1043 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1043.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1042 => caps1042.check s
  | 1043 => caps1043.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1042 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1044
