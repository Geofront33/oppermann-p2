import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1118
import FiveCheckpoint1120
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1120

def initial : PackedState := FiveCheckpoint1118.packed
def ending : PackedState := FiveCheckpoint1120.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1118 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1118.bin"
def caps1119 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1119.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1118 => caps1118.check s
  | 1119 => caps1119.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1118 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1120
