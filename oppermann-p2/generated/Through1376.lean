import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1374
import FiveCheckpoint1376
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1376

def initial : PackedState := FiveCheckpoint1374.packed
def ending : PackedState := FiveCheckpoint1376.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1374 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1374.bin"
def caps1375 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1375.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1374 => caps1374.check s
  | 1375 => caps1375.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1374 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1376
