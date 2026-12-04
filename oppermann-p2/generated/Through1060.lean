import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1058
import FiveCheckpoint1060
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1060

def initial : PackedState := FiveCheckpoint1058.packed
def ending : PackedState := FiveCheckpoint1060.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1058 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1058.bin"
def caps1059 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1059.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1058 => caps1058.check s
  | 1059 => caps1059.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1058 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1060
