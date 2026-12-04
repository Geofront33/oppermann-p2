import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1866
import FiveCheckpoint1868
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1868

def initial : PackedState := FiveCheckpoint1866.packed
def ending : PackedState := FiveCheckpoint1868.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1866 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1866.bin"
def caps1867 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1867.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1866 => caps1866.check s
  | 1867 => caps1867.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1866 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1868
