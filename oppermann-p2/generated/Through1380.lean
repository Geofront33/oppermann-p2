import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1378
import FiveCheckpoint1380
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1380

def initial : PackedState := FiveCheckpoint1378.packed
def ending : PackedState := FiveCheckpoint1380.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1378 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1378.bin"
def caps1379 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1379.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1378 => caps1378.check s
  | 1379 => caps1379.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1378 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1380
