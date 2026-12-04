import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1122
import FiveCheckpoint1124
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1124

def initial : PackedState := FiveCheckpoint1122.packed
def ending : PackedState := FiveCheckpoint1124.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1122 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1122.bin"
def caps1123 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1123.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1122 => caps1122.check s
  | 1123 => caps1123.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1122 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1124
