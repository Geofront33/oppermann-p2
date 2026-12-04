import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1120
import FiveCheckpoint1122
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1122

def initial : PackedState := FiveCheckpoint1120.packed
def ending : PackedState := FiveCheckpoint1122.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1120 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1120.bin"
def caps1121 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1121.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1120 => caps1120.check s
  | 1121 => caps1121.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1120 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1122
