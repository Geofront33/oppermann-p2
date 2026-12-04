import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1228
import FiveCheckpoint1230
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1230

def initial : PackedState := FiveCheckpoint1228.packed
def ending : PackedState := FiveCheckpoint1230.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1228 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1228.bin"
def caps1229 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1229.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1228 => caps1228.check s
  | 1229 => caps1229.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1228 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1230
