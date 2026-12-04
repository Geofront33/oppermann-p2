import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1482
import FiveCheckpoint1484
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1484

def initial : PackedState := FiveCheckpoint1482.packed
def ending : PackedState := FiveCheckpoint1484.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1482 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1482.bin"
def caps1483 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1483.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1482 => caps1482.check s
  | 1483 => caps1483.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1482 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1484
