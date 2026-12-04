import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1968
import FiveCheckpoint1970
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1970

def initial : PackedState := FiveCheckpoint1968.packed
def ending : PackedState := FiveCheckpoint1970.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1968 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1968.bin"
def caps1969 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1969.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1968 => caps1968.check s
  | 1969 => caps1969.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1968 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1970
