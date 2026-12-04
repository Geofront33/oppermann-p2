import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1978
import FiveCheckpoint1980
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1980

def initial : PackedState := FiveCheckpoint1978.packed
def ending : PackedState := FiveCheckpoint1980.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1978 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1978.bin"
def caps1979 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1979.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1978 => caps1978.check s
  | 1979 => caps1979.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1978 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1980
