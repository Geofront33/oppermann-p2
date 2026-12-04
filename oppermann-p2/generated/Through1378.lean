import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1376
import FiveCheckpoint1378
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1378

def initial : PackedState := FiveCheckpoint1376.packed
def ending : PackedState := FiveCheckpoint1378.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1376 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1376.bin"
def caps1377 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1377.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1376 => caps1376.check s
  | 1377 => caps1377.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1376 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1378
