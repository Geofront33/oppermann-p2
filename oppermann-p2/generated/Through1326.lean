import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1324
import FiveCheckpoint1326
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1326

def initial : PackedState := FiveCheckpoint1324.packed
def ending : PackedState := FiveCheckpoint1326.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1324 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1324.bin"
def caps1325 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1325.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1324 => caps1324.check s
  | 1325 => caps1325.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1324 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1326
