import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1150
import FiveCheckpoint1152
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1152

def initial : PackedState := FiveCheckpoint1150.packed
def ending : PackedState := FiveCheckpoint1152.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1150 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1150.bin"
def caps1151 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1151.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1150 => caps1150.check s
  | 1151 => caps1151.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1150 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1152
