import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1736
import FiveCheckpoint1738
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1738

def initial : PackedState := FiveCheckpoint1736.packed
def ending : PackedState := FiveCheckpoint1738.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1736 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1736.bin"
def caps1737 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1737.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1736 => caps1736.check s
  | 1737 => caps1737.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1736 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1738
