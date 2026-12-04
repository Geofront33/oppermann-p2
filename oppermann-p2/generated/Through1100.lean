import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1098
import FiveCheckpoint1100
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1100

def initial : PackedState := FiveCheckpoint1098.packed
def ending : PackedState := FiveCheckpoint1100.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1098 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1098.bin"
def caps1099 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1099.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1098 => caps1098.check s
  | 1099 => caps1099.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1098 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1100
