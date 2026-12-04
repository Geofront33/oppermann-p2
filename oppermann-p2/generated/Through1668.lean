import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1666
import FiveCheckpoint1668
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1668

def initial : PackedState := FiveCheckpoint1666.packed
def ending : PackedState := FiveCheckpoint1668.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1666 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1666.bin"
def caps1667 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1667.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1666 => caps1666.check s
  | 1667 => caps1667.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1666 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1668
