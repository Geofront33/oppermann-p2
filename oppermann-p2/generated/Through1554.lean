import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1552
import FiveCheckpoint1554
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1554

def initial : PackedState := FiveCheckpoint1552.packed
def ending : PackedState := FiveCheckpoint1554.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1552 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1552.bin"
def caps1553 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1553.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1552 => caps1552.check s
  | 1553 => caps1553.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1552 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1554
