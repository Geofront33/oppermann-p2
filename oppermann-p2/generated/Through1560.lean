import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1558
import FiveCheckpoint1560
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1560

def initial : PackedState := FiveCheckpoint1558.packed
def ending : PackedState := FiveCheckpoint1560.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1558 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1558.bin"
def caps1559 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1559.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1558 => caps1558.check s
  | 1559 => caps1559.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1558 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1560
