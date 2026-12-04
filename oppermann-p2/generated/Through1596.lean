import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1594
import FiveCheckpoint1596
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1596

def initial : PackedState := FiveCheckpoint1594.packed
def ending : PackedState := FiveCheckpoint1596.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1594 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1594.bin"
def caps1595 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1595.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1594 => caps1594.check s
  | 1595 => caps1595.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1594 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1596
