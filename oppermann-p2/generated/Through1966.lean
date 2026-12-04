import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1964
import FiveCheckpoint1966
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1966

def initial : PackedState := FiveCheckpoint1964.packed
def ending : PackedState := FiveCheckpoint1966.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1964 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1964.bin"
def caps1965 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1965.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1964 => caps1964.check s
  | 1965 => caps1965.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1964 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1966
