import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1434
import FiveCheckpoint1436
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1436

def initial : PackedState := FiveCheckpoint1434.packed
def ending : PackedState := FiveCheckpoint1436.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1434 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1434.bin"
def caps1435 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1435.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1434 => caps1434.check s
  | 1435 => caps1435.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1434 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1436
